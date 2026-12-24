# Lean proofs

Proofs that the facts hevm relies on hold for all 256-bit words.

| File | Content |
|---|---|
| `Hevm/Word.lean` | EVM word operations over `BitVec 256` |
| `Hevm/Spec.lean` | they agree with [evm-semantics](https://github.com/powdr-labs/evm-semantics) |
| `Hevm/AbstractLemmas/` | the solver lemmas, from `schema` in `src/EVM/SMT/AbstractLemmas.hs` |
| `Hevm/Rules/` | simplifier rules, from `tables`, `propTables`, `analyses`, `functions` and the interval rules in `src/EVM/Rules.hs` |
| `Hevm/Merge.lean` | merging the two sides of a `JUMPI`, from `src/EVM/Merge.hs`, against evm-semantics |
| `unproven.txt` | generated, the simplifier clauses without a proof |
| `Checks.lean` | the axioms the proofs use |

In both folders, `Statements.lean` and `Proven.lean` are generated, and `Proofs.lean` has one theorem per
statement, of the same name. `Proven.lean` fails to build if a statement has no proof.

Check everything, from the repository root:

```bash
nix develop .#lean -c sh -c "cd lean && lake build"
```

## Adding or changing a lemma or rule

1. Edit `tables`, `propTables`, `analyses` or `functions`; or `schema`, and `collectLemmas` for when a lemma fires.
2. Run `nix develop -c -- test/scripts/lean-export.sh`. The test `lean-statements-current` fails until you do.
3. Prove the new statement in `Proofs.lean`.

A new simplifier clause outside the tables has to be added to `unproven.txt`, by the same script. Prefer a
table rule: the list should only get shorter.

The rules of an analysis assume that the bounds of the operands are correct and conclude that the bound of
the term is. `aOnes`, `aLow` and `aHigh` in a statement are what the analyses found for `a`.
`Within a aFrom aTo` says that `a` is in an interval, which may wrap past `2^256`.
In the same way, `aNew` is what a function such as `dropHidden` returned for the operand `a`.

A rule with a literal `m` that is not in its left side, e.g. a common divisor, holds for every `m` that passes
its premises. How hevm picks one does not matter.

`Merge.lean` is about a model of `tryMergeForwardJump` written by hand, not generated, so a change in one has to
be made in the other. It assumes that hevm runs single instructions correctly, and that a state that passes
`checkNoSideEffects` differs from the one before only in its stack and program counter.

What the proofs do not cover: the clauses in `unproven.txt`, the Template Haskell that
compiles the tables, the smart constructors it calls, rendering a schema to SMT-LIB, the few premises
`emitClause` drops as trivially true, and the solvers.
