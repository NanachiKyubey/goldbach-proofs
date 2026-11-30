# Linnik–Goldbach finite-range Lean proof

This is the locally verified modular source for the Goldbach workbench lemma
L-goldbach-cut-627f43e777264696da357a93. Lean 4.36.0 checked the exact original
statement, including its explicit GRH hypothesis. The endpoint is
`GBLinnikLinnikComplete.exact_frozen`; the statement is printed verbatim in
`src/GBLinnikFrozenAssembly.lean` as `GBLinnikFrozenAssembly.frozen`.
The theorem is conditional, not a proof of GRH or binary Goldbach.

The main integration reflects 15 independently verified representative directions
to cover all 28. It checks both major and minor arc estimates and the inequalities
that choose d in 7–10. See `lean-verification.txt` for the locally observed axiom
audit. The modular development has 3,846 local Lean source files,
19,340,089 uncompressed source bytes, excluding Mathlib and its standard
dependencies. This reference directory is for manual review and replay, not a Workbench submission.

## Replay

With Git, Python 3 and elan installed, from this reference directory (not the repository-wide Lean project):

```sh
lake update
lake exe cache get
lake env python3 build.py
```

Mathlib is pinned to its v4.36.0 commit. `build.py` builds the bundled
modules in import order, using one Lean thread and writing to `build/`.
Allow for many modules, substantial RAM, disk and time. The final audit
should list only `propext`, `Classical.choice`, and `Quot.sound`.
The original check used the pinned Lean binary and pinned compiled Mathlib;
the complete module set was not rebuilt from scratch as part of packaging.

## Attribution

The `Hadamard` and related external analytic sources retain their original
copyright notices and are distributed with Nicholas Bulka's Apache 2.0
license. The imported project sources retain their headers and the Goldbach
repository's license is included separately.
