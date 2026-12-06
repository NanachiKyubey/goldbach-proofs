import Goldbach.DoubleSieveWholeWindow
import Goldbach.DoubleSieveWholeArc
import Goldbach.DoubleSieveWholeLow

/-! # Double sieve · module A2: the overshoot weight as a whole factor

* `Goldbach.ds_R_window_of (hV : ds_step_window) : ds_R_window` (PLAN Lemma W3,
  `DoubleSieveWholeWindow`).
* `Goldbach.ds_R_low_of (hV : ds_step_window) : ds_R_low` (PLAN Lemma W4, `DoubleSieveWholeLow`;
  the pointwise comparison on the arc of `q` is in `DoubleSieveWholeArc`). Also
  `Goldbach.ds_R_low_of_window (hW : ds_R_window) : ds_R_low` and the robust form
  `Goldbach.ds_R_low_of_eventual` (hypothesis `dsStepWindowLow`: the part of `ds_step_window` that
  the low arcs use).

The profile regularity `ds_rho_regular_of` is imported from module A1. -/
