# `hevm exec`

Run an EVM computation using specified parameters.

```plain
Usage: hevm exec [--code ARG] [--code-file ARG] [--project-type ARG] [--create]
                 [--json-trace] [--address ARG] [--caller ARG] [--origin ARG]
                 [--coinbase ARG] [--value ARG] [--nonce ARG] [--gas ARG]
                 [--number ARG] [--timestamp ARG] [--slot-number ARG] [--basefee ARG]
                 [--blobbasefee ARG] [--blob-hashes ARG]
                 [--priority-fee ARG] [--gaslimit ARG] [--gasprice ARG]
                 [--maxcodesize ARG] [--prev-randao ARG] [--chainid ARG]
                 [--rpc ARG] [--block ARG] [--ask-smt-iterations ARG]
                 [--loop-detection-heuristic ARG] [--no-decompose]
                 [--solver ARG] [--debug] [--calldata ARG] [--trace]
                 [--verb ARG] [--root ARG] [--assertion-type ARG]
                 [--smt-timeout ARG] [--smt-memory ARG] [--smtdebug]
                 [--dump-unsolved ARG] [--num-solvers ARG]
                 [--max-iterations ARG] [--promise-no-reent]
                 [--max-buf-size ARG] [--max-width ARG] [--max-depth ARG]
                 [--no-simplify] [--only-deployed] [--cache-dir ARG]
```

Concretely execute a given EVM bytecode with the specified parameters. Minimum
required flags: either you must provide `--code` or you must both pass `--rpc`
and `--address`. For a full listing of options, see `hevm exec --help`.

If the execution returns an output, it will be written
to stdout. Exit code indicates whether the execution was successful or
errored/reverted.

## Simple example usage

```shell
$ hevm exec --code 0x647175696e6550383480393834f3 --gas 0xff
"Return: 0x647175696e6550383480393834f3"
```

Which says that given the EVM bytecode `0x647175696e6550383480393834f3`, the Ethereum
Virtual Machine will put `0x647175696e6550383480393834f3` in the RETURNDATA.

To execute a mainnet transaction:

```shell
$ export ETH_RPC_URL=https://mainnet.infura.io/v3/YOUR_API_KEY_HERE
$ export TXHASH=0xd2235b9554e51e8ff5b3de62039d5ab6e591164b593d892e42b2ffe0e3e4e426
hevm exec --caller $(cast tx $TXHASH from) --address $(cast tx $TXHASH to) \
    --calldata $(cast tx $TXHASH input) --rpc $ETH_RPC_URL \
    --block $(($(cast tx $TXHASH blockNumber)-1)) --gas $(cast tx $TXHASH gas)
```

## Contract creation

`--create` runs initcode. Amsterdam permits up to 131,072 bytes of
initcode and 65,536 bytes of deployed code, inclusive. For experiments
with `exec` or `symbolic`, `--maxcodesize` overrides the deployment limit
in bytes; the initcode limit is twice that value. These are limits on
creation, not on calls to already deployed code. The Foundry test
harness retains a separate, larger limit for test contracts.

An oversized creation transaction is invalid. Oversized input to
`CREATE` or `CREATE2` instead halts the frame executing that opcode.
If the child returns too much runtime code, creation fails and the
parent can continue with a zero result.

## Slot number

`SLOTNUM` (`0x4b`) reads the block's consensus slot, not its timestamp or
block number. `--slot-number` accepts a decimal or hexadecimal uint64 and
overrides `slotNumber` from RPC. If neither supplies a slot, `exec` uses zero.

## Blob context

`--blob-hashes` supplies the transaction's ordered, comma-separated list of
up to six 32-byte hex hashes starting with `01`. The default is no blobs.
`--blobbasefee` sets the positive price per unit of blob gas returned by
`BLOBBASEFEE`, even for transactions without blobs. It defaults to 1, or
with `--rpc` is computed from `excessBlobGas` using the Amsterdam schedule.
For a block using other parameters, override the price explicitly.

## RPC cache

State fetched with `--rpc` at a fixed block (`--block` for `exec` and
`symbolic`, `--number` for `test`) is saved to
`$XDG_CACHE_HOME/hevm/rpc/<chain id>/` (usually `~/.cache/hevm/rpc/`; on
Windows `%LOCALAPPDATA%\hevm\rpc\`) and
reused by later runs at that block, so they don't fetch it again.
`--cache-dir DIR` uses `DIR` instead, and `--no-rpc-cache` turns the cache off.
State at the latest block is not cached.
