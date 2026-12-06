import Goldbach.DoubleSieveVariance
import Goldbach.DoubleSieveBox
import Goldbach.DoubleSieveProfileRegular

/-! # Double sieve · module V: the closed form of Theorem V

`ds_step_window_of` with its two inputs discharged by the theorems of module B
(`ds_box_window_fixed_of`, which contains module T) and module A1 (`ds_rho_regular_of`).
The interface theorem `ds_step_window_of` itself is in `Goldbach/DoubleSieveVariance.lean` and does
not import these proofs. -/

namespace Goldbach

/-- Theorem V (PLAN §2.6) without hypotheses: the restricted step variance of the overshoot
weight, under `DirichletLZerosOnLine` (inside `ds_step_window`). -/
theorem ds_step_window_closed : ds_step_window :=
  ds_step_window_of ds_box_window_fixed_of ds_rho_regular_of

end Goldbach
