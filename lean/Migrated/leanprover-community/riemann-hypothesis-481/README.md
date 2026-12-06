# Riemann Hypothesis analysis library (481 modules)

This package supplies the analysis modules that Goldbach Frontier imports. It does not supply the proof of GRH.

The upstream mirror does not include a license file. This branch does not contain its source files. The restore script downloads the 481 modules from the pinned revision, verifies their hashes, and applies the local port edits.

From the repository root, run:

```sh
python3 lean/Migrated/leanprover-community/riemann-hypothesis-481/restore_sources.py
```

The script uses Python 3.10 or later and requires network access. It does not run Lean or Lake. It refuses to replace source files with different content.

The snapshot uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The last CI build did not pass in full. A compiler cache does not establish that a module passes a fresh build.
