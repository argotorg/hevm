#!/usr/bin/env bash
# Regenerate the Lean statements from the Haskell definitions. Run inside `nix develop`.
set -euo pipefail
HEVM_UPDATE_LEAN=1 cabal run -j"$(nproc)" -f ci -f devel test -- -p lean-statements-current
