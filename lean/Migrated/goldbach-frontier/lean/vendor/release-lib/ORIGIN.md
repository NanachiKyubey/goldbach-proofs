# Origin: `vendor/release-lib` (fetched, not redistributed)

- **What:** 481 `.lean` modules under `Development/`, `Formalism/`, `Lemmata/` and `ReciprocityTheory/`.
- **Role in the build:** they supply the truncated explicit formula and the unit-window zero counts for Dirichlet
  L-functions that `vendor/bridge/GRHCharacterSum.lean` imports, through
  `Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ChebyshevPsiProgressionRelativeError` and
  `Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExplicitFormulaDirichletZerosRightHalf`.
  This project does not use that development's proof of GRH; GRH comes from `vendor/grh-compact`.
- **Source:** the original Lean development of the Riemann Hypothesis and of GRH for Dirichlet L-functions by
  Levent Alpöge, with Claude, released 20 November 2026 (`https://alpo.ge/remark.pdf`), as mirrored unchanged at
  `https://github.com/leanprover-community/riemann-hypothesis`, commit
  `40e56bab026552e089d7afcfeff08d2defb9c005` ("Mirror the submission exactly as published"), directory `src/`.
  It targets Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the versions used here.
- **Why the files are not in this repository:** that release carries no licence file. Run
  `scripts/fetch_original_library.sh` to download the 481 files from the mirror; the script checks each one against
  [MANIFEST.sha256](MANIFEST.sha256). The files are used unmodified.
- **Compiler options:** `-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -DmaxHeartbeats=4000000 --tstack=400000`.
