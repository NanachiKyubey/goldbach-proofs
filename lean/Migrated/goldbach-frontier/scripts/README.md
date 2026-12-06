# Build and Verification Scripts

This directory contains the Lean 4 build and axiom-auditing tools for the cleaned `goldbach-frontier` tree together with the standalone exact-rational verifiers for the level-3 certificates in [../certificates/](../certificates/README.md). All scripts avoid hardcoded local paths and accept environment variables or CLI flags.

## Lean Build and Verification Tools

- [build.sh](build.sh) — dependency-order Lean 4 module compiler (`-j/--jobs`, resumable `.olean` caching, per-module wall time and peak RSS logging, `LEAN_PATH` support for prebuilt Mathlib, optional `--wait-slot-lock` / `--slot-lock-prefix` file locking via `flock`, and an end summary line with modules built, failures, wall time, and peak memory). Leaves `LEAN_NUM_THREADS` unchanged.
- [axioms.lean](axioms.lean) — Lean 4 axiom auditor that imports `Goldbach.Unconditional` and prints `#print axioms` for `Goldbach.Unconditional.all_level1_checked` and every one of the 113 level-1 theorems stated under `Goldbach/Unconditional/` (to be run after the full rebuild of the cleaned tree).
- [axioms_canonical.lean](axioms_canonical.lean) — the same report for the 58 theorems of `Goldbach.Unconditional.Canonical`, the key results restated with every project definition expanded.
- [ReplayRoots.lean](ReplayRoots.lean) — fresh-kernel replay of named declarations: re-checks their whole dependency closure in an empty kernel environment and refuses any axiom beyond the three standard ones.
- [fetch_original_library.sh](fetch_original_library.sh) — downloads the 481 files of the original GRH development at the pinned commit and checks each against `lean/vendor/release-lib/MANIFEST.sha256`.
- [verify.md](verify.md) — step-by-step commands and measured cost estimates for running (1) the full rebuild of the cleaned tree, (2) the post-rebuild axiom report, and (3) an independent kernel replay of the rebuilt environment.

## Level-3 Certificate Verifiers (`scripts/level3/`)

These scripts check the finite part of the two provisional level-3 bounds, that is, the certificates in [../certificates/](../certificates/README.md). They do not check the analytic part: that each estimate behind a tag (`KW-1`, `KW-1c`, `LM-3`, `FM-1`) holds on the region where the certificate uses it, and that the certificate then implies the exponent. That part is in the unrefereed working notes in [../notes/level3/](../notes/level3/README.md). Passing every script does not prove a level-3 bound.

All five scripts in `scripts/level3/` use only the Python standard library (`fractions.Fraction`, `decimal`, `json`, `gzip`, `multiprocessing`), enforce active Python assertions (`if not __debug__`), default to reading [../certificates/](../certificates/README.md), and accept `--cert-dir` (and optional `--out` to save a JSON report):

- [level3/cert_audit.py](level3/cert_audit.py) — replays the integer alternating score, terminal comonotone coupling, explicit factored-tag allocations, and SHA-256 score digest against `*-audit.json` and `*-price.json` (a few seconds per certificate).
- [level3/check_admissions.py](level3/check_admissions.py) — checks that each of the 511 spectral and 44 Dirichlet-only active factored tags sits on a clipped box that satisfies the numeric range conditions of its estimate, by exact polytope vertex enumeration cross-checked against greedy exchange, plus Dirichlet-only purity checks (~1 s). It does not check that the estimate itself holds in that range.
- [level3/check_comparison.py](level3/check_comparison.py) — stress-tests the cap-cutting exchange maximizer across 25,000 random and boundary boxes, verifies pointwise off-prime dominance $K(x, y) \le F(x) G(y)$, checks exact equality of the double layer-cake integral with comonotone coupling, and audits wall coincidences (~15 s).
- [level3/check_accounting.py](level3/check_accounting.py) — verifies absence of double counting across all archived signatures and 2-/3-bin tuples, checks first-principles divisor and 3-way cofactor counts on interior rational prime-exponent points, checks $k = 2$ analytic logarithms to 80 decimal digits and higher-degree exact `Fraction` cubatures, and checks every guard and $10^{-12}$ allowance sign (~10 s).
- [level3/recompute_nets.py](level3/recompute_nets.py) — performs a complete 100% from-scratch exact rational recomputation of both certificates (base rough-simplex hyperplane partitioning, degree volume identities, cap-clipping, Bareiss determinants, verified Grundmann–Möller cubature at $Q = 10^{26}$ — $10{,}000\times$ finer than the archived $Q = 10^{22}$ — 100% interval-overlap verification across all `68,929` spectral and `38,079` Dirichlet rows, and both outward and correlated lower nets; ~7.5 min total on 4 cores, `< 1 GB` RAM).

*(Note: the earlier internal research script `clip.py` depended on historical template-generation and search helpers in the internal working tree and is omitted here so no verification logic is altered; `level3/recompute_nets.py` together with `level3/cert_audit.py` provides the complete standalone from-scratch verification directly from the archived certificates.)*

See [../VERIFY.md](../VERIFY.md) for the full verification record and current status of the cleaned tree.
