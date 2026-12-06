# Verification Record

This document records the Lean toolchain, upstream dependency pins, forbidden-construct audit, original-tree axiom and cumulative kernel-checking records, measured computational costs, and the verification status of this cleaned `goldbach-frontier` tree. Every measurement below is copied directly from recorded build, replay, and export logs; quantities not recorded in the logs are marked explicitly as not recorded.

---

## Verification status of this tree

This tree has been rebuilt in full, and its entry points have been audited on the rebuilt environment. Commands are in [scripts/verify.md](scripts/verify.md).

- **Full rebuild: done, 29 November 2026.** [scripts/build.sh](scripts/build.sh) `--all --skip-buckets heavy`, Lean `v4.33.1`, `-DautoImplicit=false` for all project modules. Final summary line: `failures=0 blocked=0 total=6675`.

  | Part of the tree | Modules |
  |---|---:|
  | `Goldbach.*` (proofs, certificates, `Goldbach.Challenge`, `Goldbach.Unconditional.*`, `Goldbach.Published.*`) | 5,288 |
  | Bridge to the GRH proof (`GoldbachBridge.*` and its supporting modules) | 105 |
  | Compact GRH proof (`lean/vendor/grh-compact`) | 795 |
  | Original GRH release (`lean/vendor/release-lib`, fetched by [scripts/fetch_original_library.sh](scripts/fetch_original_library.sh)) | 481 |
  | Prime number theorem (`lean/vendor/pnt`) | 6 |
  | **Total** | **6,675** |

  The compile records of these modules add up to 19.7 hours of single-module wall time. The largest peak memory of one module was 14.0 GiB (`GoldbachBridge.ChenMesh`), then 13.5 GiB (`Goldbach.DoubleSieve4SignAuxEval`); certificate modules of the `29/225` witness reached 11.0 GiB. The build ran in several resumed passes, with up to ten Lean processes inside a 24 GiB memory-limited control group. The 178 modules under [lean/heavy/](lean/heavy/README.md) (the older `23/160` and `1/7` milestones, with files that need 15 to 29 GiB each) are outside the default build and were not rebuilt in this tree.
- **Axiom report: done, 29 November 2026.** [scripts/axioms.lean](scripts/axioms.lean) on the rebuilt environment lists 117 declarations: `Goldbach.Unconditional.all_level1_checked`, the 113 level-1 theorems, `Goldbach.Published.level2_checked` and the two level-2 theorems. Every one reports `[propext, Classical.choice, Quot.sound]`; none reports `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other axiom.
- **Restatements: done, 29 November 2026.** [scripts/axioms_canonical.lean](scripts/axioms_canonical.lean) lists the 58 theorems of `Goldbach.Unconditional.Canonical`, which restate the key results with every project definition expanded; every one reports `[propext, Classical.choice, Quot.sound]`.
- **Fresh-kernel replay on this tree: partial, by choice.** [scripts/ReplayRoots.lean](scripts/ReplayRoots.lean) re-checks the dependency closure of named declarations in an empty kernel environment and refuses any axiom beyond the three standard ones. A replay repeats, in one process, the exact arithmetic of the certificates that the rebuild has already checked, and takes hours for each certificate family. Those closures were replayed on the development tree (section 3.2), so on this tree only the following have been run:

  | Group | Declarations replayed | Closure | Result |
  |---|---|---:|---|
  | Smoke test | `goldbach_unconditional_iff_neg_one_mem_or_double` | 6,558 | passed, 29 November 2026 |
  | Four powers of two | `linnik_four_powers_grh_unconditional`, `linnik_four_powers_grh_weighted_unconditional` | — | not completed: stopped at a 45-minute limit on 29 November 2026 (peak 12 GiB); these two theorems were checked on the development tree by the compact-GRH proof stream |

One change to a proof file was made during the rebuild. In `Goldbach/Unconditional/Companions.lean` the theorem `dual_family_exceptional_unconditional` is now stated by its name in `Goldbach.Challenge` and proved from `Goldbach.DualFamily.dual_family_exceptional_sdiff` (new module `Goldbach/DualFamilyComplement.lean`), and an import of `Goldbach.EnergyThirdChecks` was added. The reason is that the compact GRH library declares a classical decidability instance globally, so a statement about `(ZMod N)ˣ` written out in a file that imports it carries a different `Fintype` instance than the same statement in `Goldbach.Challenge`. On the development tree the wrapper had not been compiled against the compact library directly; the two were joined at the level of exported proofs.

Before this rebuild the same theorems were kernel-checked on the original development tree; sections 3 to 5 keep that record.

---

## 1. Toolchain, Mathlib, and Upstream GRH Pin

| Component | Exact Value Used in Verification | Notes |
|---|---|---|
| Lean 4 toolchain | `leanprover/lean4:v4.33.1` (commit `819816b2`) | Pinned in [lean-toolchain](lean-toolchain); used for all compilation, fresh kernel replays, and NDJSON proof exports. |
| Mathlib revision | `0df444a360eaa60ab8c11dca51a86af692955474` | Pinned in [lake-manifest.json](lake-manifest.json); prebuilt for Lean `v4.33.1` and never modified. |
| Upstream GRH repository | `https://github.com/lsernau/grh-lean` (Apache-2.0) | Compact edition, vendored under [lean/vendor/grh-compact/](lean/vendor/grh-compact/PATCHES.md). |
| Pinned upstream GRH commit | `72fead102f663d5c7a407964a13dc0cf9d977207` | Verified from upstream clone `HEAD`. |

### Backport of `grh-compact` to Lean v4.33.1

Upstream `grh-lean/grh-compact` targets Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. To compile inside a single Lean `v4.33.1` environment alongside `Goldbach.*`:

- **57** files in `lean/vendor/grh-compact/src/` carry proof-script, tactic, notation, or coexistence patches (including renaming one root-level internal identifier `nabla` to `borelNabla` in 9 files to avoid a collision with `PrimeNumberTheoremAnd.Wiener`), and **1** compatibility file (`lean/vendor/grh-compact/src/Lib/General/Compat433.lean`) is added. All edits are documented in [lean/vendor/grh-compact/PATCHES.md](lean/vendor/grh-compact/PATCHES.md) and captured in [lean/vendor/grh-compact/backport-v4.33.1.diff](lean/vendor/grh-compact/backport-v4.33.1.diff).
- **`lean/vendor/grh-compact/src/Statements.lean` and `lean/vendor/grh-compact/src/Main.lean` are byte-identical** to upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
- On the original build, all **795** modules compiled on Lean `v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and fresh kernel replay of the five theorems in `Main` (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) passed through **206,407** declarations with axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Forbidden Constructs Audit

The project prohibits all seven constructs that bypass or weaken the Lean 4 kernel:

- `sorry`
- `axiom`
- `native_decide`
- `unsafe`
- `implemented_by`
- `extern`
- `opaque`

All finite rational and combinatorial certificates (for example the 9,996-simplex DS6 `29/225` witness and the 19,128-simplex DS7 `19/150` witness) are checked inside the kernel via `decide +kernel` rather than `native_decide`, so neither `Lean.ofReduceBool` nor `Lean.trustCompiler` enters any proof closure.

A full source scan of this cleaned tree (`goldbach-frontier/lean/` and `scripts/axioms.lean`) finds the following. (`scripts/ReplayRoots.lean` is a checking tool and not a proof module; its `main` is marked `unsafe` because loading compiled modules requires it.)

- **0** non-comment occurrences of any of the seven forbidden constructs across all project modules (`lean/Goldbach/` — including `Goldbach/Unconditional/` and `Goldbach/Challenge.lean` — `lean/vendor/bridge/`, `lean/vendor/grh-compact/src/`, `lean/vendor/release-lib/`, and `scripts/axioms.lean`). In particular, unlike the original cumulative join stream, this cleaned tree contains **no stand-in `axiom` anywhere**: `Goldbach/Unconditional/*.lean` import `Main` directly.
- **0** occurrences in the vendored prime-number-theorem files under `lean/vendor/pnt/` as well. The upstream files carried a blueprint tool (with one `unsafe` initializer and a kernel-skipping load option) and two placeholder lemmas proved by `sorry`, all outside the closure of the two theorems used here; this tree removes them by deletions only (see [lean/vendor/pnt/ORIGIN.md](lean/vendor/pnt/ORIGIN.md) and `blueprint-strip.diff`). No Lean file of the tree now uses `sorry`; the word occurs once, in a comment of `lean/Goldbach/Challenge.lean`.

---

## 3. Axioms Recorded on the Original Tree

Two independent mechanisms recorded the axiom closure of the headline theorems on the original tree (prior to mechanical renaming to `Goldbach.*`):

### 3.1 Exported Cumulative Proof Streams

Every declaration emitted into the NDJSON solution streams is logged in its `.decls` manifest with its declaration kind (`"inductive"`, `"def"`, `"thm"`, `"axiom"`, etc.):

- **Compact-GRH unconditional stream (stages 0–10; 303,986 accepted solution declarations)**: across `s0.decls` and `a1.decls` through `a10.decls`, the **only** `"kind":"axiom"` records are:
  ```text
  propext
  Quot.sound
  Classical.choice
  ```
  In particular, `LFunction_eq_zero_re` is recorded in `s0.decls` as `"kind":"thm"`, and stage 10 (`a10.decls`, 10 new records: `classicalFailures` plus the transfer and classical `29/225` theorems) added zero axioms. None of `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appears anywhere in the stream. This covers `goldbach_unconditional_classical_twenty_nine_225ths`, `goldbach_unconditional_twenty_nine_225ths`, its three energy companions, and all other level-1 theorems in [README.md](README.md).
- **Conditional stream (stages 0–15; 171,447 accepted solution declarations)**: across `s0.decls` and `a1.decls` through `a15.decls`, the **only** `"kind":"axiom"` records are likewise:
  ```text
  propext
  Quot.sound
  Classical.choice
  ```
  This covers `goldbach_exceptional_classical_29_225`, `goldbach_exceptional_double_sieve6`, and its three `29/225` energy companions alongside 39 earlier conditional theorems (stage 15 also recorded `#print axioms` directly for `classical_bound_of_dyadic_bound` and `goldbach_exceptional_classical_29_225`: `[propext, Classical.choice, Quot.sound]`).

### 3.2 Fresh Lean Kernel Replay Logs on the Original Tree

Independent fresh-environment kernel replays on the original tree recorded `Axioms in closure: [propext, Classical.choice, Quot.sound]` and `All requested declarations passed fresh kernel replay.` for:

| Replay Target (Cleaned Tree Equivalent) | Named Roots | Closure Size (Decls) | Recorded Axioms |
|---|---:|---:|---|
| Compact GRH `Main` | 5 | 206,407 | `[propext, Classical.choice, Quot.sound]` |
| Earlier 13-theorem unconditional bundle | 13 | 215,081 | `[propext, Classical.choice, Quot.sound]` |
| `Goldbach.DoubleSieve6Data225Certificate` (`29/225` witness) | 15,929 | 87,958 | `[propext, Classical.choice, Quot.sound]` |
| DS6 generic modules (39 modules) | 123 | varies by module | `[propext, Classical.choice, Quot.sound]` (2 smaller closures use `[propext, Quot.sound]`) |
| `Goldbach.DoubleSieve4` (`83/641` + 3 energy forms) | 4 | 97,238 | `[propext, Classical.choice, Quot.sound]` |
| `Goldbach.DoubleSieve3` (`17/131` + energy + few pairs) | 5 | 86,305 | `[propext, Classical.choice, Quot.sound]` |
| `Goldbach.DoubleSieve7Data150Endpoint` (`19/150`, level 2) | 6 | 157,570 | `[propext, Classical.choice, Quot.sound]` |

*Note:* on the original tree, `goldbach_exceptional_classical_29_225` and the four top-level theorems of `DoubleSieve6Compact225` were verified end-to-end by stages 14–15 of the conditional cumulative stream and stages 9–10 of the compact-GRH unconditional stream, while the entire finite certificate (`compact225_certificate`, 87,958 declarations) and all 123 generic DS6 roots passed fresh replay above. After the full rebuild of this cleaned tree, [scripts/axioms.lean](scripts/axioms.lean) and an independent kernel replay will directly audit the rebuilt `Goldbach.Unconditional` environment (see [scripts/verify.md](scripts/verify.md)).

---

## 4. How the Original-Tree Cumulative Kernel Checks Worked

Because combining the compact GRH proof with thousands of sharded certificate modules exceeded single-process replay budgets on the original tree, end-to-end kernel verification used a **cumulative windowed kernel-checking** pipeline:

1. **Lean compilation**: proof modules were compiled individually with Lean `v4.33.1` (`-DautoImplicit=false`) against prebuilt Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the vendored libraries.
2. **Stage-0 export**: a Lean `v4.33.1` port of the `LeanExport` NDJSON writer (format 3.1.0) serialized the closed dependency cone of `Main.LFunction_eq_zero_re` from the backported `grh-compact` build into `s0.ndjson` (202,950 declaration records, 93,216,577 expressions, 5.17 GB) and wrote its declared-name skip set `s0.skip`.
3. **Incremental append stages**: for stage $k \ge 1$, the exporter serialized new target theorem closures with `--no-meta --skip=s<k-1>.skip` and disjoint table-index bases into `a<k>.ndjson`. Every constant already in `s<k-1>.ndjson` (including `LFunction_eq_zero_re`) was skipped rather than re-declared, so every reference in `a<k>.ndjson` resolved to the already-checked theorem in `s<k-1>.ndjson`. Concatenating `s<k-1>.ndjson` and `a<k>.ndjson` produced `s<k>.ndjson`.
4. **Independent challenge export**: a minimal challenge file importing only Mathlib and definition-only modules stated each target theorem (as an `axiom` to be justified by the solution stream, or — for the stage-15/stage-10 classical transfer — as a theorem deduced directly inside the challenge file from the justified dyadic bound) and exported it to `c<k>.ndjson`.
5. **Retention planning and cached windowed kernel checking**: a retention planner partitioned `s<k>.ndjson` into bounded-memory windows (1,048,576-expression target window size). A resident windowed Lean-kernel checker verified `s<k>.ndjson` against `c<k>.ndjson`, reusing its cached checkpoint for the unchanged prefix of `s<k-1>.ndjson`, type-checking the boundary window and all newly appended declarations, and confirming that every challenge axiom was justified by a theorem of matching type in the accepted solution stream.

### Final Stage Summaries (Original Tree)

- **Conditional cumulative stream (stage 15 — classical `29/225` transfer atop stage 14)**:
  - Stage 14 (`29/225` dyadic + energy): append `a14.ndjson` 299,667,394 bytes (47,613 decl records); `reused 123748 solution declarations, checked 47690`; `accepted 171438 solution declarations and 52046 challenge declarations`.
  - Stage 15 (classical `4 ≤ n ≤ X` bound): append `a15.ndjson` 410,191 bytes (9 decl records, 7,016 expressions); cumulative solution `s15.ndjson` 1,739,712,733 bytes (~1.62 GiB); challenge `c15.ndjson` 352,070,741 bytes (52,060 decl records); checker result: `reused 170067 solution declarations, checked 1380, checkpoint at window 29`; `accepted 171447 solution declarations and 52060 challenge declarations` (elapsed `0:51.63`).
- **Compact-GRH unconditional cumulative stream (stage 10 — classical `29/225` transfer atop stage 9)**:
  - Stage 9 (`29/225` dyadic + energy): append `a9.ndjson` 297,932,569 bytes (46,224 decl records); `reused 253919 solution declarations, checked 50057`; `accepted 303976 solution declarations and 58183 challenge declarations`.
  - Stage 10 (classical `4 ≤ n ≤ X` bound): append `a10.ndjson` 432,471 bytes (10 decl records, 7,019 expressions); cumulative solution `s10.ndjson` 6,489,978,497 bytes (~6.04 GiB); challenge `c10.ndjson` 407,966,742 bytes (58,196 decl records); checker result: `reused 301046 solution declarations, checked 2940, checkpoint at window 111`; `accepted 303986 solution declarations and 58196 challenge declarations` (elapsed `2:40.34`), with `LFunction_eq_zero_re` resolved to the proved compact-GRH theorem from stage 0.
  - Stage 11 (level-2 `19/150` from the published Kloosterman hypothesis alone, dyadic and classical forms): append `a11.ndjson` 199,334,892 bytes (75,441 decl records); cumulative solution `s11.ndjson` 6,689,313,389 bytes (~6.23 GiB); challenge `c11.ndjson` 407,997,740 bytes (58,214 decl records); checker result: `reused 301046 solution declarations, checked 78381, checkpoint at window 114`; `accepted 379427 solution declarations and 58214 challenge declarations` (elapsed `1:03:27`). The challenge states the two theorems with the single hypothesis `PublishedKloostermanBoundWith (1 / 2)`; Dirichlet GRH is the proved theorem from stage 0.

---

## 5. Measured Verification Costs

### 5.1 Original-Tree Check Logs

All figures below are taken directly from recorded timing logs. Where a log recorded wall-clock time or planner RSS only, missing worker CPU-hour or peak-RSS figures are marked explicitly as not recorded.

| Verification Step (Original Tree) | Scope | Wall-Clock Time | CPU Time | Peak Memory (RSS / Cgroup) |
|---|---|---:|---:|---:|
| Compact GRH `Main` fresh replay | 5 theorems, 206,407 decls | 19 min | not recorded in log | 11.4 GB RSS |
| Compact GRH base NDJSON export (`s0.ndjson`) | 202,950 decl records (5.17 GB) | 3m 47.14s | not recorded in log | 14,028,900 KiB (~13.38 GiB) RSS |
| Single-build unconditional replay (earlier 13-theorem bundle) | 13 earlier level-1 theorems, 215,081 decls | 44 min | not recorded in log | 29.6 GB RSS |
| DS6 `29/225` final-layout witness build | 1,610 generated Lean files | 15,557.54 summed wrapper s (~4.32 build-h) | not recorded separately | 11,539,620 KiB (~11.01 GiB) score-phase peak; 11.82 GB max file RSS |
| DS6 `29/225` fresh witness replay (`DoubleSieve6Data225Certificate`) | 15,929 named roots, 87,958 decls | 3h 16m 48s | 11,786.60 s (~3.27 CPU-h; 99% CPU) | 10,501,440 KiB (~10.01 GiB) RSS |
| Conditional cumulative stream, stage 14 (`29/225`) | 47,690 checked / 123,748 reused (171,438 total) | Planner 0.71 s; client 1h 54m 24s | not recorded in stage log (`LEAN_NUM_THREADS=2` default) | Planner 75,556 KiB RSS; worker peak not recorded |
| Conditional cumulative stream, stage 15 (classical `29/225`) | 1,380 checked / 170,067 reused (171,447 total) | Planner 0.59 s; client 0:51.63 | not recorded in stage log | Planner 75,672 KiB RSS; worker peak not recorded |
| Compact-GRH unconditional stream, stage 9 (`29/225`) | 50,057 checked / 253,919 reused (303,976 total) | Planner 3.54 s; client 1h 54m 50s | not recorded in stage log (`LEAN_NUM_THREADS=4`) | Planner 97,600 KiB RSS; worker capped at 24 GiB cgroup (`MemorySwapMax=0`) |
| Compact-GRH unconditional stream, stage 10 (classical `29/225`) | 2,940 checked / 301,046 reused (303,986 total) | Planner 2.40 s; client 2:40.34 | not recorded in stage log | Planner 97,752 KiB RSS; capped at 24 GiB |
| Compact-GRH unconditional stream, stage 11 (level-2 `19/150`, single hypothesis) | 78,381 checked / 301,046 reused (379,427 total) | Planner 2.53 s; client 1h 03m 27s | not recorded in stage log | Planner 100,144 KiB RSS; capped at 24 GiB |
| Compact-GRH unconditional stream, stage 3 (cold retry, 68 new roots) | 230,692 checked / 0 reused | Planner 2.17 s; client 58m 40.52s | not recorded in stage log | 27.5 GiB cgroup peak (40 GiB temporary cap) |
| Compact-GRH unconditional stream, stage 8 (`83/641`) | 18,876 checked / 238,876 reused (257,752 total) | Planner 2.79 s; client 1h 30m 59s | not recorded in stage log | Planner 97,856 KiB RSS; capped at 24 GiB |
| DS4 `83/641` build and fresh replay | 651 shard files; replay 4 roots, 97,238 decls | Shards 291.19 summed wrapper min (~4.85 build-h); replay 5h 12m 15s | not recorded separately | Shards 3.15 GiB; soundness file 13.78 GiB; replay 14.11 GiB RSS |
| DS3 `17/131` build and fresh replay | 174 shard files; replay 5 roots, 86,305 decls | Shards 109.8 summed wrapper min (~1.83 build-h); replay 2h 42m 36s (9,756.12 s) | not recorded separately | Shards 2.06 GiB; replay 9,141,252 KiB (~8.72 GiB) RSS |
| DS7 `19/150` level-2 build and fresh replay | 1,389 files; replay 6 roots, 157,570 decls | Builds 16,595.59 summed wrapper s (~4.61 build-h); replay 3h 32m 14s (12,734.44 s) | not recorded separately | Builds 9,041,988 KiB (~8.62 GiB); replay 9,209,752 KiB (~8.78 GiB) RSS |

### 5.2 Measured Rebuild Cost of This Tree

From the per-module records of the rebuild completed on 29 November 2026 (prebuilt Mathlib excluded):

- **Default build, 6,675 modules:** 19.7 hours of single-module wall time in total with `LEAN_NUM_THREADS=2`; divide by the number of parallel jobs for an estimate of elapsed time. Slowest module: `GoldbachBridge.ChenMesh`, 195 s. Largest peak memory: 14.0 GiB (`GoldbachBridge.ChenMesh`), 13.5 GiB (`Goldbach.DoubleSieve4SignAuxEval`), 11.1 GiB (`Goldbach.DoubleSieve3SignAuxEval`), 11.0 GiB (certificate modules of the `29/225` witness).
- **Resident memory is mostly shared.** Every Lean process maps the same compiled Mathlib, so ten processes that each report 7 to 9 GiB ran together inside a 24 GiB control group. `scripts/build.sh` can limit concurrency by expected peak memory (`--mem-budget-gb`) and wait for free memory before each launch (`--min-avail-gb`).
- **Not in the default build:** the 178 modules under `lean/heavy/`, whose largest files need 15 to 29 GiB each.

---

## 6. Why a Full Build Is Not Run in CI

The GitHub Actions workflow in [.github/workflows/ci.yml](.github/workflows/ci.yml) checks Markdown links only. A full Lean build and kernel replay are not run in CI for three concrete reasons:

1. **Memory exceeds standard CI runners.** Standard GitHub-hosted Linux runners provide 7–16 GB RAM. Individual modules peak at 14.0 GiB (`GoldbachBridge.ChenMesh`), 13.5 GiB (`Goldbach.DoubleSieve4SignAuxEval`) and 11.0 GiB (certificate modules of the `29/225` witness), and a monolithic fresh replay on the original tree peaked at `29.6 GiB`.
2. **Runtime exceeds standard CI job limits.** Rebuilding the tree took 19.7 module-hours (about 7 hours of elapsed time at `-j 3`), and the kernel replays take several hours more, beyond GitHub Actions' 6-hour limit per job.
3. **Build-artifact footprint.** The default build comprises 6,675 Lean modules (about 90 MB of source) plus prebuilt Mathlib and several gigabytes of compiled `.olean` artifacts, exceeding standard CI cache budgets.

To run the full rebuild, axiom check, and kernel replay locally, follow [scripts/verify.md](scripts/verify.md).
