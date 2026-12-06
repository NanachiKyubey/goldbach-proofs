import Goldbach.Main2
import Goldbach.ACInput

/-!
# Goldbach.Main3: the sub-square-root bound from published additive combinatorics

`Goldbach.goldbach_subroot` (in `Main2`) assumes `DenseProgressionFromEnergy`.  Here that
hypothesis is replaced by statements closer to the literature, the passage between them being
formal (`Goldbach.ACInput`):

* `BSGEnergy` (the same statement as `BSGStatement`): the Balog–Szemerédi–Gowers theorem in
  energy form, for finite sets of integers;
* `SandersProperProgression`: Sanders's Bogolyubov–Ruzsa theorem for finite sets of integers
  (Analysis & PDE 5 (2012), Theorem 1.1, with `S = −B`): if `|B − B| ≤ D|B|` then `2B − 2B`
  contains a proper generalized arithmetic progression of rank `≤ C (1 + log D)^C` and size
  `≥ |B| exp(−C (1 + log D)^C)`;
* or, weaker and sufficient, `LongTranslateStatement`: `2B − 2B` contains an arithmetic
  progression `{a + d j : j < H}` with `log|B| ≤ C (1 + log D)^C (1 + log H)`.

None of these three is proved in this file.
-/

namespace Goldbach

/-- Sums, from Balog–Szemerédi–Gowers and Sanders's theorem. -/
theorem goldbach_subroot_of_literature (H : DirichletLZerosOnLine) (hBSG : BSGEnergy)
    (hS : SandersProperProgression) : SumSubrootBound :=
  goldbach_subroot H (denseProgressionFromEnergy_of_properProgression hBSG hS)

/-- Differences, from Balog–Szemerédi–Gowers and Sanders's theorem. -/
theorem goldbach_subroot_diff_of_literature (H : DirichletLZerosOnLine) (hBSG : BSGEnergy)
    (hS : SandersProperProgression) : DiffSubrootBound :=
  goldbach_subroot_diff H (denseProgressionFromEnergy_of_properProgression hBSG hS)

/-- Sums, from Balog–Szemerédi–Gowers and a long progression in `2B − 2B`. -/
theorem goldbach_subroot_of_translate (H : DirichletLZerosOnLine) (hBSG : BSGStatement)
    (hLT : LongTranslateStatement) : SumSubrootBound :=
  goldbach_subroot H (denseProgressionFromEnergy_of_translate hBSG hLT)

/-- Differences, from Balog–Szemerédi–Gowers and a long progression in `2B − 2B`. -/
theorem goldbach_subroot_diff_of_translate (H : DirichletLZerosOnLine) (hBSG : BSGStatement)
    (hLT : LongTranslateStatement) : DiffSubrootBound :=
  goldbach_subroot_diff H (denseProgressionFromEnergy_of_translate hBSG hLT)

end Goldbach
