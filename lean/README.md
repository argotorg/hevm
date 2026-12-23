# Lean proofs

Proofs that the facts hevm relies on hold for all 256-bit words.

| File | Content |
|---|---|
| `Hevm/Word.lean` | EVM word operations over `BitVec 256` |
| `Hevm/Spec.lean` | they agree with [evm-semantics](https://github.com/powdr-labs/evm-semantics) |
| `Hevm/AbstractLemmas/Statements.lean` | generated from `schema` in `src/EVM/SMT/AbstractLemmas.hs` |
| `Hevm/AbstractLemmas/Proofs.lean` | one theorem per statement, of the same name |
| `Hevm/AbstractLemmas/Proven.lean` | generated, fails to build if a statement has no proof |
| `Checks.lean` | the axioms the proofs use |

Check everything, from the repository root:

```bash
nix develop .#lean -c sh -c "cd lean && lake build"
```

## Adding or changing an abstract arithmetic lemma

1. Edit `schema`, and `collectLemmas` for when it fires.
2. Run `nix develop -c -- test/scripts/lean-export.sh`. The test `lean-statements-current` fails until you do.
3. Prove the new statement in `Proofs.lean`.

What the proofs do not cover: rendering a schema to SMT-LIB, the few premises `emitClause` drops as
trivially true, and the solvers.
