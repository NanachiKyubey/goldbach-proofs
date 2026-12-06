import Goldbach.SieveRange2Rough
import Goldbach.SieveRange2Buchstab
import Goldbach.SieveRange2Mean
import Goldbach.SieveRange2GapShell
import Goldbach.SieveRange2Pieces
import Goldbach.SieveRange2Closing

/-!
# Goldbach.SieveRange2: the Buchstab range of Theorem B

Under the Riemann hypothesis for Dirichlet L-functions (the explicit hypothesis
`DirichletLZerosOnLine`), for every `θ > 0.1841084030870174` the even numbers in `[X, 2X]` that are not
a sum of two primes number at most `C_θ · X^θ`.

Stage 2 of the Buchstab minorant proof. The one-step Buchstab minorant now has sieve exponent
`t > t₀`, where `t₀` is a certified rational just above the zero `0.18411…` of the minorant's mean.
The rough-number counts (`SieveRange2Rough`), the Buchstab function with its delay equation and certified
rational enclosures (`SieveRange2Buchstab`), the mean (`SieveRange2Mean`), the gap and the usable shell
(`SieveRange2GapShell`), the exact decomposition (`SieveRange2Pieces`) and the closing
(`SieveRange2Closing`) are chained here. Every statement used is an interface of `SieveRange2Defs`.
-/

namespace Goldbach

/-- **The Goldbach exceptional set below 0.1842.** Under GRH for Dirichlet L-functions, for every
`θ > 0.1841084030870174` there is `C` such that for every `X ≥ 3` at most `C · X^θ` even numbers in
`[X, 2X]` are not a sum of two primes. -/
theorem goldbach_exceptional_buchstab (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (1841084030870174 / 10000000000000000 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  have hPositive : sr2_positive := sr2_positive_of
  have hDelay : sr2_delay := sr2_delay_of
  have hRough : sr2_rough_count := sr2_rough_count_of
  have hSigns : sr2_signs := sr2_signs_of
  have hMean : sr2_mean := sr2_mean_of hRough hDelay hPositive
  have hUsable : sr2_usable_mass := sr2_usable_mass_of hSigns hMean hPositive
  have hNorm : sr2_weight_norm := sr2_weight_norm_of hSigns
  have hDecomp : sr2_decomposition := sr2_decomposition_of
  have hSizes : sr2_rect_sizes := sr2_rect_sizes_of
  have hModes : sr2_rect_modes := sr2_rect_modes_of
  have hTypeI : sr2_typeI_mass := sr2_typeI_mass_of
  exact sr2_target_of hPositive hUsable hNorm hDecomp hSizes hModes hTypeI H θ hθ

end Goldbach
