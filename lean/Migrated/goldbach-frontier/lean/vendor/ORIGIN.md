# Vendored Libraries

This directory contains the external and companion Lean 4 modules required by the transitive import closure of `Goldbach.Unconditional` (all Level-1 theorems) and `Goldbach.DoubleSieve7Data150Endpoint` (the Level-2 `19/150` theorem), compiled under Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

| Directory | Modules | Origin | Modifications |
| --- | ---: | --- | --- |
| [`grh-compact/`](grh-compact/PATCHES.md) | 795 | `https://github.com/lsernau/grh-lean` (`grh-compact/src` @ `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | Backported to Lean v4.33.1 + Mathlib `0df444a` (57 files modified, 1 file added; `Statements.lean` and `Main.lean` byte-identical to upstream). See [grh-compact/PATCHES.md](grh-compact/PATCHES.md) and [grh-compact/backport-v4.33.1.diff](grh-compact/backport-v4.33.1.diff). |
| [`release-lib/`](release-lib/ORIGIN.md) | 481 (fetched, not redistributed) | The original Lean development of RH and GRH (L. Alpöge, with Claude, 20 Nov 2026), mirrored at `https://github.com/leanprover-community/riemann-hypothesis` @ `40e56bab026552e089d7afcfeff08d2defb9c005`: explicit formula and Dirichlet zero-count modules | None. Downloaded by `scripts/fetch_original_library.sh` and checked against `MANIFEST.sha256`; that release carries no licence file. |
| [`bridge/`](bridge/ORIGIN.md) | 105 | Companion transfer and short-interval modules from this project's parent development | Normalized under the `GoldbachBridge` namespace and module prefix; one header comment rewritten neutrally (`GRHCharacterSum.lean`). |
| [`pnt/`](pnt/ORIGIN.md) | 6 | Subset of `PrimeNumberTheoremAnd` @ `55270df807213fc3584523d09e0311d7dc073ff5` (Apache-2.0) | Two files changed by deletions only: blueprint annotations and four declarations outside the closure of `WeakPNT` and `WeakPNT_AP` removed (see `blueprint-strip.diff`). |
