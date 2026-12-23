# Lean proofs

Proofs that the facts hevm relies on hold for all 256-bit words.

| File | Content |
|---|---|
| `Hevm/Word.lean` | EVM word operations over `BitVec 256` |
| `Hevm/Spec.lean` | they agree with [evm-semantics](https://github.com/powdr-labs/evm-semantics) |
| `Hevm/AbstractLemmas/` | the solver lemmas, from `schema` in `src/EVM/SMT/AbstractLemmas.hs` |
| `Hevm/Rules/` | simplifier rules, from `tables` in `src/EVM/Rules.hs` |
| `Checks.lean` | the axioms the proofs use |

In both folders, `Statements.lean` and `Proven.lean` are generated, and `Proofs.lean` has one theorem per
statement, of the same name. `Proven.lean` fails to build if a statement has no proof.

Check everything, from the repository root:

```bash
nix develop .#lean -c sh -c "cd lean && lake build"
```

## Adding or changing a lemma or rule

1. Edit `tables`; or `schema`, and `collectLemmas` for when a lemma fires.
2. Run `nix develop -c -- test/scripts/lean-export.sh`. The test `lean-statements-current` fails until you do.
3. Prove the new statement in `Proofs.lean`.

What the proofs do not cover: rules in `src/EVM/Expr.hs` that are not in a table, the Template Haskell that
compiles the tables, the smart constructors it calls, rendering a schema to SMT-LIB, the few premises
`emitClause` drops as trivially true, and the solvers.
