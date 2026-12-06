import Goldbach.SieveRangeMean
import Goldbach.SieveRangeGap
import Goldbach.SieveRangeLevels
import Goldbach.SieveRangeShell
import Goldbach.SieveRangePieces
import Goldbach.SieveRangeClosing

/-!
# Goldbach.SieveRange: the Goldbach exceptional set below one third

Under the Riemann hypothesis for Dirichlet L-functions (the explicit hypothesis
`DirichletLZerosOnLine`), for every `θ > 1/4` the even numbers in `[X, 2X]` that are not a sum of two
primes number at most `C_θ · X^θ`.

The proof replaces one factor of the prime convolution by a one-step Buchstab
minorant `W` of the primes on `(X/4, X/2]`. At a Goldbach failure the mixed convolution `W * Λ` has no
positive terms apart from prime powers, while its model value is a fixed proportion of `X`
(`SieveRangeMean`, `SieveRangeGap`). The minorant splits exactly into Type I sums and bilinear
rectangles whose short variable always lies in the admissible range (`SieveRangePieces`). The large
spectrum of a putative exceptional set is counted level by level (`SieveRangeLevels`), the mixed mass
is localized to a usable shell (`SieveRangeShell`), and the weighted Schur test, the common quotient and
the step-variance bound for the primes give the contradiction (`SieveRangeClosing`).

This file only chains the module theorems; every statement it uses is an interface of
`SieveRangeDefs`.
-/

namespace Goldbach

/-- **The Goldbach exceptional set below one third.** Under GRH for Dirichlet L-functions, for every
`θ > 1/4` there is `C` such that for every `X ≥ 3` at most `C · X^θ` even numbers in `[X, 2X]` are not a
sum of two primes. -/
theorem goldbach_exceptional_quarter (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 4 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  have hSigns : sr_signs := sr_signs_of
  have hMean : sr_mean := sr_mean_of
  have hGap : sr_failure_gap := sr_failure_gap_of hSigns hMean
  have hDiv : sr_divisor_budget := sr_divisor_budget_of
  have hSpec : sr_spectrum_size := sr_spectrum_size_of
  have hEnergy : sr_level_energy := sr_level_energy_of
  have hSecond : sr_second_arc := sr_second_arc_of
  have hNorms : sr_global_norms := sr_global_norms_of hSigns
  have hShell : sr_usable_shell :=
    sr_usable_shell_of hSigns hGap hDiv hSpec hEnergy hSecond
  have hDecomp : sr_decomposition := sr_decomposition_of
  have hSizes : sr_rect_sizes := sr_rect_sizes_of
  have hProduct : sr_product_modes := sr_product_modes_of
  have hModes : sr_rect_modes := sr_rect_modes_of hDiv
  have hTypeI : sr_typeI_mass := sr_typeI_mass_of hDiv hSecond hSpec hEnergy
  exact sr_target_of hNorms hShell hDecomp hSizes hProduct hModes hTypeI hDiv H θ hθ

end Goldbach
