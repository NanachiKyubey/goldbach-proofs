import Goldbach.DoubleSieveWhole
import Goldbach.DoubleSieveVarianceClosed

/-! # Double sieve · module A2: the closed forms of Lemmas W3 and W4

`ds_R_window_of` and `ds_R_low_of` with their input `ds_step_window` discharged by module V's
closed theorem `ds_step_window_closed` (which contains modules T, B and A1). The interface
theorems themselves are in `Goldbach/DoubleSieveWholeWindow.lean` and
`Goldbach/DoubleSieveWholeLow.lean` and do not import these proofs. -/

namespace Goldbach

/-- PLAN Lemma W3 without hypotheses (GRH inside `ds_R_window`). -/
theorem ds_R_window_closed : ds_R_window := ds_R_window_of ds_step_window_closed

/-- PLAN Lemma W4 without hypotheses (GRH inside `ds_R_low`). -/
theorem ds_R_low_closed : ds_R_low := ds_R_low_of ds_step_window_closed

end Goldbach
