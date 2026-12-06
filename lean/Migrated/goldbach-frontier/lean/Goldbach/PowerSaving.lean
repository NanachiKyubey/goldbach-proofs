import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingGap
import Goldbach.PowerSavingShell
import Goldbach.PowerSavingTypeI
import Goldbach.PowerSavingBoxes
import Goldbach.PowerSavingRows
import Goldbach.PowerSavingProgressions

/-!
# Goldbach.PowerSaving: a power saving for the Goldbach exceptional set

Under the Riemann hypothesis for Dirichlet L-functions (the explicit hypothesis
`DirichletLZerosOnLine`), the even numbers in `[X, 2X]` that are not a sum of two primes number at
most `C · X^(49/100)`.

The proof keeps the exceptional set `A` inside the
large sieve.  A set `A` of exceptions of size about `X^(49/100)` forces `S − S*` to carry a fixed share
of its mean square on the grid points where the transform of `A` is large (`PowerSavingGap`,
`PowerSavingShell`).  Heath-Brown's identity splits `S` into bilinear pieces (`PowerSavingTypeI`,
`PowerSavingBoxes`).  For a piece, the Fejér bilinear sieve weighted by the squared transform of `A`
bounds its mean square by a row that is an exact sum over differences of `A` (`WeightedRow`); a large
row forces many triples `(a, a', n')`, `n' ∣ a − a'`, whose quotient is a near-period of the frequency
(`PowerSavingRows`).  Double counting over the good grid points and orthogonality on the grid then
contradict the step-uniform progression bound `goldbach_progression_sum_sqrt` (`PeriodClosing`,
`PowerSavingProgressions`).

This file only chains the module theorems; every statement it uses is an interface of
`PowerSavingDefs`.
-/

namespace Goldbach

/-- **Power saving for the Goldbach exceptional set.**  Under GRH for Dirichlet L-functions there is
`C` such that for every `X ≥ 3` at most `C · X^(49/100)` even numbers in `[X, 2X]` are not a sum of
two primes. -/
theorem goldbach_power_saving (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ ((49 : ℝ) / 100) := by
  have hLog : ps_log_budget := ps_log_budget_of
  have hDiv : ps_divisor_budget := ps_divisor_budget_of
  have hGeom : ps_interval_geom := ps_interval_geom_of
  have hWeights : ps_model_weights := ps_model_weights_of
  have hGap : ps_signed_gap := ps_signed_gap_of hLog
  have hArc : ps_arc_bounds := ps_arc_bounds_of hLog hWeights
  have hShell : ps_shell_mass := ps_shell_mass_of hLog hWeights hGap
  have hDiscard : ps_box_discard := ps_box_discard_of hLog hDiv hGeom
  have hBox : ps_box_package :=
    ps_box_package_of hLog hDiv hGeom ps_hb_boxes_of hDiscard hShell
  have hGood : ps_good_piece := ps_good_piece_of hBox hArc
  have hCommon : ps_common_quotients := ps_common_quotients_of hDiv
  obtain ⟨C, hC, h⟩ := ps_target_of hLog hDiv hCommon hShell hGood H
  refine ⟨C, hC, fun X hX => ?_⟩
  have hX' := h X hX
  have he : (1 / 2 - c₀ : ℝ) = (49 : ℝ) / 100 := by norm_num [c₀]
  rwa [he] at hX'

end Goldbach
