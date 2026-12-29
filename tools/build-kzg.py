#!/usr/bin/env python3
"""Build portable blst and c-kzg for hevm, from the same pins in Nix and MSYS2."""

import hashlib
import json
import os
from pathlib import Path
from shutil import copyfile
from subprocess import check_call
import sys
import tempfile


# Ethereum mainnet trusted_setup.txt, distributed with c-kzg.
SETUP_SHA256 = 'd39b9f2d047cc9dca2de58f264b6a09448ccd34db967881a6713eacacf0f26b7'


def embed_setup(source, header):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != SETUP_SHA256:
        raise ValueError('Unexpected KZG trusted setup digest')
    n1, n2, *points = data.decode('ascii').splitlines()
    if (n1, n2) != ('4096', '65') or len(points) != 2 * 4096 + 65:
        raise ValueError('Invalid KZG trusted setup counts')
    # File order differs from load_trusted_setup's argument order.
    with header.open('w') as out:
        for name, start, count, size in [('g1_lagrange', 0, 4096, 48),
                                         ('g2_monomial', 4096, 65, 96),
                                         ('g1_monomial', 4161, 4096, 48)]:
            out.write(f'static const uint8_t kzg_{name}[] = {{\n')
            for line in points[start:start + count]:
                point = bytes.fromhex(line)
                if len(point) != size:
                    raise ValueError(f'Invalid {name} point length')
                out.write(''.join(f'0x{b:02x},' for b in point) + '\n')
            out.write('};\n')


def build(prefix, directory, shared):
    sources = json.loads(Path(__file__).with_name('kzg-sources.json').read_text())
    for name, pin in sources.items():
        # Nix supplies fixed-output downloads. MSYS2 downloads the same archives.
        if name.upper() + '_SRC' in os.environ:
            archive = Path(os.environ[name.upper() + '_SRC'])
        else:
            archive = directory / (name + '.tar.gz')
            check_call(['curl', '--retry', '5', '-fsSL', pin['url'], '-o', archive])
        if hashlib.sha256(archive.read_bytes()).hexdigest() != pin['sha256']:
            raise ValueError(f'Unexpected {name} archive digest')
        (directory / name).mkdir()
        check_call(['tar', 'xzf', archive, '--strip-components=1', '-C', directory / name])

    lib = prefix / 'lib'
    include = prefix / 'include'
    lib.mkdir(parents=True, exist_ok=True)
    include.mkdir(parents=True, exist_ok=True)
    blst = directory / 'blst'
    ckzg = directory / 'ckzg' / 'src'
    embed_setup(ckzg / 'trusted_setup.txt', include / 'kzg-trusted-setup-data.h')

    # Avoid build-host ADX detection; blst does runtime CPU dispatch instead.
    flags = ['-shared'] if shared else []
    check_call(['sh', 'build.sh', '-U__ADX__', '-D__BLST_PORTABLE__', *flags], cwd=blst)
    copyfile(blst / 'libblst.a', lib / 'libblst.a')
    for name in ('blst.h', 'blst_aux.h'):
        copyfile(blst / 'bindings' / name, include / name)
    # ckzg.c is upstream's single translation unit, also used by its bindings.
    cc = os.environ.get('CC', 'cc')
    check_call([cc, '-O2', '-fPIC', '-I.', '-I', include, '-c', 'ckzg.c', '-o', 'ckzg.o'], cwd=ckzg)
    check_call([os.environ.get('AR', 'ar'), 'rcs', lib / 'libckzg.a', 'ckzg.o'], cwd=ckzg)
    # GHC loads both shared libraries for Template Haskell in regular Nix builds.
    if shared:
        darwin = sys.platform == 'darwin'
        suffix = '.dylib' if darwin else '.so'
        blst_lib = lib / ('libblst' + suffix)
        ckzg_lib = lib / ('libckzg' + suffix)
        copyfile(blst / blst_lib.name, blst_lib)
        if darwin:
            check_call(['install_name_tool', '-id', blst_lib, blst_lib])
        check_call([cc, '-dynamiclib' if darwin else '-shared', 'ckzg.o',
                    '-L', lib, '-lblst', '-o', ckzg_lib], cwd=ckzg)
    for header in ckzg.glob('**/*.h'):
        relative = header.relative_to(ckzg)
        if relative.parts[0] != 'test':
            (include / relative.parent).mkdir(exist_ok=True)
            copyfile(header, include / relative)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(sys.argv[1]).resolve(), Path(tmp), '--shared' in sys.argv)
