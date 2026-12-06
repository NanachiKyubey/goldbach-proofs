import Goldbach.PowerSaving
import Goldbach.PowerSavingProgressionRange

/-!
# Goldbach.PowerSavingRange: every exponent above `2/5`

The progression closing gives, under GRH, `#sumFailures X ≤ C_c · X^(1/2 − c)` for every
`0 < c < 1/10`, that is, every exponent above `2/5`.
-/

namespace Goldbach

/-- The interface `ps_no_subset`, with all its inputs discharged. -/
theorem ps_no_subset_holds : ps_no_subset := by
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
  exact ps_no_subset_of hLog hDiv hCommon hShell hGood

/-- **Power saving, every exponent above `2/5`.**  Under GRH for Dirichlet L-functions, for every
`0 < c < 1/10` there is `C` such that for every `X ≥ 3` at most `C · X^(1/2 − c)` even numbers in
`[X, 2X]` are not a sum of two primes. -/
theorem goldbach_power_saving_range (H : DirichletLZerosOnLine) (c : ℝ) (hc : 0 < c)
    (hc' : c < 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c) :=
  ps_progression_range_of ps_no_subset_holds c hc hc' H

end Goldbach
