import Goldbach.Main3
import Goldbach.BSG

/-!
# Goldbach.Main4: the sub-square-root bound with one additive-combinatorial input

With the Balog–Szemerédi–Gowers theorem formalized (`Goldbach.bsgStatement`), the bound
`#sumFailures X ≤ C √X exp(-(log X)^η)` needs, besides the Riemann hypothesis for Dirichlet
L-functions, exactly one statement that is not proved here:

`LongTranslateStatement`: if `|B − B| ≤ D |B|` for a finite nonempty set `B` of integers, then
`2B − 2B` contains an arithmetic progression `{a + d j : j < H}`, `d ≠ 0`, with
`log |B| ≤ C (1 + log D)^C (1 + log H)`.

It follows from Sanders's Bogolyubov–Ruzsa theorem (Analysis & PDE 5 (2012), Theorem 1.1) by
taking the longest side of the proper progression; see `Goldbach.ACInput`.
-/

namespace Goldbach

open Finset

/-- Sums: GRH and a long progression in `2B − 2B` give the bound below the square root. -/
theorem goldbach_subroot_of_bogolyubov (H : DirichletLZerosOnLine)
    (hLT : LongTranslateStatement) : SumSubrootBound :=
  goldbach_subroot_of_translate H bsgStatement hLT

/-- Differences. -/
theorem goldbach_subroot_diff_of_bogolyubov (H : DirichletLZerosOnLine)
    (hLT : LongTranslateStatement) : DiffSubrootBound :=
  goldbach_subroot_diff_of_translate H bsgStatement hLT

/-- Both representations at once. -/
theorem goldbach_subroot_both_of_bogolyubov (H : DirichletLZerosOnLine)
    (hLT : LongTranslateStatement) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  goldbach_subroot_both H (denseProgressionFromEnergy_of_translate bsgStatement hLT)

/-- The same from Sanders's theorem in its proper-progression form. -/
theorem goldbach_subroot_of_sanders (H : DirichletLZerosOnLine)
    (hS : SandersProperProgression) : SumSubrootBound :=
  goldbach_subroot_of_bogolyubov H (longTranslateStatement_of_properProgression hS)

end Goldbach
