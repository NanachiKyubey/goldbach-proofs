# Verifying this tree

Three checks, in order of cost. The results obtained on 29 November 2026 are recorded in
[../VERIFY.md](../VERIFY.md).

1. Rebuild the tree with [build.sh](build.sh). Lean's kernel checks every declaration of a module when
   the module is compiled, including the finite certificates, which are checked by `decide +kernel`.
2. Print the axioms of the entry-point theorems with [axioms.lean](axioms.lean).
3. Optionally, replay named declarations in a fresh kernel with [ReplayRoots.lean](ReplayRoots.lean).

The level-3 certificates do not involve Lean; see the last section.

## Prerequisites

- **Lean:** `leanprover/lean4:v4.33.1` (pinned in [../lean-toolchain](../lean-toolchain)).
- **Mathlib:** commit `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies, pinned in
  [../lake-manifest.json](../lake-manifest.json) and compiled for Lean `v4.33.1`.
- **The original GRH release.** Its 481 files are not redistributed here. Fetch them once; the script
  downloads each file at the pinned commit and checks it against
  `lean/vendor/release-lib/MANIFEST.sha256`:

  ```bash
  bash scripts/fetch_original_library.sh
  ```

- **Memory and disk.** One module peaks at 14.0 GiB (`GoldbachBridge.ChenMesh`); certificate modules
  reach 11 GiB. Most of a Lean process's resident memory is the shared, memory-mapped Mathlib, so
  several processes need far less than the sum of their reported sizes: ten ran together inside a
  24 GiB limit. Allow about 10 GiB of disk for compiled files and logs.

Set these for your machine:

```bash
export LEAN_BIN="lean"                       # the Lean v4.33.1 binary
export PREBUILT_MATHLIB="/path/to/lib/lean:..."   # colon-separated: Mathlib, its dependencies, Lean's own library
export OUT_DIR="/path/to/build-out"          # compiled files, _logs/, build.log
export LEAN_NUM_THREADS=2
```

If `PREBUILT_MATHLIB` is empty, `build.sh` looks in `.lake/packages/*/.lake/build/lib/lean` and asks
`lean --print-libdir`.

## Step 1: rebuild

`build.sh` compiles modules in dependency order without calling `lake build`, skips modules whose
compiled file is up to date, logs wall time and peak memory per module, and ends with a `SUMMARY`
line. It can be interrupted and resumed.

The default build (6,675 modules: everything behind the 113 level-1 theorems and the level-2 `19/150`
theorem):

```bash
LEAN_PATH="$PREBUILT_MATHLIB" bash scripts/build.sh \
  --all --skip-buckets heavy \
  -j 3 --lean "$LEAN_BIN" --out "$OUT_DIR"
```

Only the headline `29/225` theorems (about half of the tree):

```bash
LEAN_PATH="$PREBUILT_MATHLIB" bash scripts/build.sh \
  -j 3 --lean "$LEAN_BIN" --out "$OUT_DIR" \
  Goldbach.ClassicalForm225 Goldbach.DoubleSieve6Compact225 Main
```

Useful options:

- `--dry-plan` prints the number of modules per part of the tree and exits.
- `--min-avail-gb N` waits until `N` GiB of memory are available before starting each Lean process.
- `--mem-budget-gb B` limits concurrency by the expected peak memory of the modules (taken from the
  log of earlier runs; `--mem-default-gb` sets the assumption for modules never seen).
- `--wait-slot-lock PREFIX --slots N` shares the machine with other builds through file locks.

On a shared machine, run the build inside a memory-limited control group, so that a miscalculation
stops the build and nothing else:

```bash
systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=1G -p OOMPolicy=continue \
  bash scripts/build.sh --all --skip-buckets heavy -j 8 --mem-budget-gb 90 --min-avail-gb 10 \
    --lean "$LEAN_BIN" --out "$OUT_DIR"
```

The build has succeeded when the last line reads `failures=0 blocked=0 total=6675`. On the reference
run the module times added up to 19.7 hours; divide by the number of jobs for the elapsed time.

The 178 modules under `lean/heavy/` (two older milestones) are not part of the default build; their
largest files need 15 to 29 GiB each. See [../lean/heavy/README.md](../lean/heavy/README.md).

## Step 2: axiom report

```bash
LEAN_PATH="$OUT_DIR:$PREBUILT_MATHLIB" "$LEAN_BIN" -DautoImplicit=false scripts/axioms.lean \
  > "$OUT_DIR/axioms-report.txt"
```

The report lists 117 declarations: `Goldbach.Unconditional.all_level1_checked`, the 113 level-1
theorems, `Goldbach.Published.level2_checked` and the two level-2 theorems. Each must report exactly
`[propext, Classical.choice, Quot.sound]`. To check:

```bash
python3 - "$OUT_DIR/axioms-report.txt" <<'PY'
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
items = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
bad = [(n, sorted({a.strip() for a in ax.split(",") if a.strip()} - allowed)) for n, ax in items]
bad = [b for b in bad if b[1]]
print(f"checked={len(items)} nonstandard={len(bad)}")
for name, extra in bad:
    print("UNEXPECTED AXIOM:", name, extra)
sys.exit(0 if len(items) == 117 and not bad else 1)
PY
```

The same check for the 58 restatements of `Goldbach.Unconditional.Canonical` (the key results with every
project definition expanded): run `scripts/axioms_canonical.lean` in the same way and expect 58 declarations.

The level-2 theorems take a bound for sums of Kloosterman sums as an explicit hypothesis
(`Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`); it appears in their statements, not among their
axioms.

## Step 3 (optional): fresh-kernel replay

`ReplayRoots.lean` loads a compiled module, collects the transitive dependencies of the named
declarations, refuses any `unsafe` or `partial` dependency and any axiom other than the three standard
ones, and re-checks the whole closure in an empty kernel environment. `lean` must be on `PATH`.

```bash
LEAN_PATH="$OUT_DIR:$PREBUILT_MATHLIB" "$LEAN_BIN" --run scripts/ReplayRoots.lean \
  Goldbach.Unconditional.Companions \
  Goldbach.Unconditional.linnik_four_powers_grh_unconditional \
  Goldbach.Unconditional.linnik_four_powers_grh_weighted_unconditional
```

For the `29/225` theorems use the module `Goldbach.Unconditional.DoubleSieve` and the declarations
`goldbach_unconditional_classical_twenty_nine_225ths`, `goldbach_unconditional_twenty_nine_225ths` and
the three energy forms; for level 2 use `Goldbach.Published.Spectral150`.

A replay repeats in one process the exact arithmetic of the certificates. On the development tree the
`29/225` witness took 3 h 17 min (10 GiB), the `83/641` closure 5 h 12 min (14 GiB) and the `19/150`
closure 3 h 32 min (9 GiB); those records are in [../VERIFY.md](../VERIFY.md), section 3.2.

## Level-3 certificates

The certificates of the two provisional level-3 bounds (`6183/50000` and `64209/500000`) are checked with
the Python standard library only (run without `-O`). These commands check the finite certificates; they do not
check the analytic part, which is in the unrefereed working notes in [../notes/level3/](../notes/level3/README.md):

```bash
python3 -B scripts/level3/cert_audit.py last66c last66c --verify
python3 -B scripts/level3/cert_audit.py d128418c d128418win --verify
python3 -B scripts/level3/check_admissions.py
python3 -B scripts/level3/check_comparison.py
python3 -B scripts/level3/check_accounting.py
python3 -B scripts/level3/recompute_nets.py --jobs 4
```

The first five commands finish in under 30 seconds in total. The last recomputes both certificates
from scratch in exact rational arithmetic in about 7.5 minutes with less than 1 GB of memory.
