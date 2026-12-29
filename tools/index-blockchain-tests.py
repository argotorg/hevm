#!/usr/bin/env python3
"""Check blockchain fixtures against the release index before hevm parses them."""

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path


def read_json(path):
    try:
        return json.loads(path.read_bytes())
    except ValueError as exc:
        raise ValueError(f"{path}: {exc}") from exc


def index_fixtures(root):
    # IDs are only unique within a file. Don't infer forks from paths:
    # a single file can include cases for several different networks.
    expected = defaultdict(dict)
    for case in read_json(root / ".meta" / "index.json")["test_cases"]:
        if case["format"] != "blockchain_test":
            continue
        path, name = case["json_path"], case["id"]
        if name in expected[path]:
            raise ValueError(f"{path}: duplicate case in release index: {name}")
        expected[path][name] = case["fork"]

    tests = root / "blockchain_tests"
    for path in sorted(tests.rglob("*.json")):
        actual = {name: case["network"] for name, case in read_json(path).items()}
        if expected.pop(path.relative_to(root).as_posix(), None) != actual:
            raise ValueError(f"{path}: case IDs or networks differ from release index")
        yield path.relative_to(tests).as_posix(), actual

    if expected:
        raise ValueError(f"Missing {len(expected)} fixture files, including {next(iter(expected))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="extracted fixtures directory")
    parser.add_argument("--output", type=Path, help="write a per-file case index")
    args = parser.parse_args()

    index = dict(index_fixtures(args.root))
    counts = Counter(fork for cases in index.values() for fork in cases.values())
    if not counts:
        raise ValueError("No blockchain tests found")
    for fork, count in sorted(counts.items()):
        print(f"{fork}: {count}")
    if args.output:
        args.output.write_text(json.dumps(index, sort_keys=True), encoding="utf-8")


if __name__ == "__main__":
    main()
