# Origin: `vendor/bridge`

- **Module count:** 105 `.lean` files:
  - 66 modules under `GoldbachBridge/`, providing rough-reflection and positive-density estimates imported by `Goldbach.WindowDensity` and `Goldbach.ShortIntervals` (including `GoldbachBridge.GoldbachPositiveDensity`).
  - 8 transfer modules (`GRHCharacterSum`, `GRHPrimeWindows`, `GoldbachPrimeReciprocalWindow`, `MellinAPClasses`, `ProgressionGoldbachDensity`, `ProgressionPrimeIntervals`, `ShortGoldbachDensity`, `ShortPrimeIntervals`) bridging `Statements`, `vendor/release-lib/`, and `PrimeNumberTheoremAnd.Wiener` to `Goldbach.*`.
  - 30 Mellin-window and short-interval modules (`MellinRichWindows`, `MellinZetaStrip`, `MovingGoldbach`, `PositiveWindowDensity`, `ShiftedPairSieve`, `ShortMultiplierMoment`, and their Mellin grid/Fejer dependencies) plus `ProgressionPairMaximum`.
- **Modifications from working tree:**
  - Normalized parent-repository bridge namespace and module prefix to `GoldbachBridge`.
  - One header comment line in `GRHCharacterSum.lean` rewritten neutrally.
- **Compiler options:** Built with `-DautoImplicit=false`.
- **License:** Apache License, Version 2.0 (authored as part of this project).
