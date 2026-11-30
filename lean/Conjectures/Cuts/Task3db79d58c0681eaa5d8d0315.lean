import Mathlib

namespace Conjectures.Cuts.Task3db79d58c0681eaa5d8d0315_aux

theorem half_le_full (x2 x3 x4 : ℝ) (hx2 : (0 : ℝ) ≤ x2) (hx3 : (0 : ℝ) ≤ x3)
    (hx4 : (0 : ℝ) < x4) : x2 / (2 : ℝ) * x3 / x4 ≤ x2 * x3 / x4 := by
  have hnonneg : (0 : ℝ) ≤ x2 * x3 / x4 :=
    div_nonneg (mul_nonneg hx2 hx3) hx4.le
  have hid : x2 / (2 : ℝ) * x3 / x4 = x2 * x3 / x4 / 2 := by ring
  linarith

end Conjectures.Cuts.Task3db79d58c0681eaa5d8d0315_aux

theorem Conjectures.Cuts.Task3db79d58c0681eaa5d8d0315 :
∀ (x1 x2 x3 x4 : ℝ), (0 : ℝ) ≤ x1 → (0 : ℝ) ≤ x2 → (0 : ℝ) ≤ x3 → (0 : ℝ) < x4 → x1 ≤ x2 / (2 : ℝ) * x3 / x4 → x1 ≤ x2 * x3 / x4 := by
  intro x1 x2 x3 x4 _hx1 hx2 hx3 hx4 h
  exact le_trans h
    (Conjectures.Cuts.Task3db79d58c0681eaa5d8d0315_aux.half_le_full x2 x3 x4 hx2 hx3 hx4)
