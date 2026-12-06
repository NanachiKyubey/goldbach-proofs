# Origin: `vendor/pnt`

Six files from **PrimeNumberTheoremAnd**, needed for `WeakPNT` and `WeakPNT_AP` (`PrimeNumberTheoremAnd.Wiener`), which
`vendor/bridge/ShortPrimeIntervals.lean` and `vendor/bridge/ProgressionPrimeIntervals.lean` use.

- Upstream repository: `https://github.com/AlexKontorovich/PrimeNumberTheoremAnd` (Apache License, Version 2.0)
- Pinned upstream commit: `55270df807213fc3584523d09e0311d7dc073ff5`
- Files: `PrimeNumberTheoremAnd/{Fourier,SmoothExistence,Sobolev,Wiener}.lean`,
  `PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean`,
  `PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean`.

## Modifications

Four files are byte-identical to the pinned commit. `Wiener.lean` and `SmoothExistence.lean` are changed **by deletions
only** ([blueprint-strip.diff](blueprint-strip.diff) has no added line):

- the line `import Architect`, every `@[blueprint …]` annotation and every `blueprint_comment` block. Upstream uses
  the LeanArchitect tool to generate its blueprint; that tool contains an `unsafe` initializer and a load option that
  skips kernel checking, which have no place in the import closure of this project;
- four declarations of `Wiener.lean` outside the closure of `WeakPNT` and `WeakPNT_AP`: the placeholders
  `prelim_decay_2` and `prelim_decay_3` (proved upstream by `sorry`), the definition `AbsolutelyContinuous` used only
  by them, and `decay_alt`, which depends on `prelim_decay_3`.

After the change both theorems compile and depend only on `[propext, Classical.choice, Quot.sound]`.
Upstream and vendored SHA-256 digests of all six files are in [pinned-sources.json](pinned-sources.json).
