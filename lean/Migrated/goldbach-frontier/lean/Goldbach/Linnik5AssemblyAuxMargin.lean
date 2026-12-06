import Goldbach.Linnik5Defs

/-!
# Module 5H, part 1: the numerical margin `margin5 > 1/2`

`margin5 = 2 C₂ mainFloor5 - height5 · pairConstant5 = 2 C₂ B(σ) - (2/3) height5 log 2` with
`B(s) = jointMin5 - c (s - 16/9) - height5 (C_s - 1) s`, `c = 43/400`, `C_s = 4`. `B` is
decreasing, `B(1952/1000) = 0.444443… > 0`, so with `6601/10000 < C₂`, `σ < 1952/1000` and
`log 2 < 694/1000` the margin exceeds `1014729750041/1944000000000 = 0.52198… > 1/2`.
No upper bound for `C₂` and no sign of `σ` is used.
-/

namespace Goldbach

open Linnik Linnik5

namespace Lk5H

/-- The normalized five-power margin exceeds `1/2`, from the K = 4 constants. -/
theorem margin_of_constants (htwin : lk_twin) (hsum : lk_order_sum) : lk5_margin := by
  obtain ⟨-, hC₂, -, hlog⟩ := htwin
  obtain ⟨-, hσ⟩ := hsum
  unfold lk5_margin margin5 mainFloor5 pairConstant5 height5 selbergCs selbergC₁ jointMin5 coeff3
  -- the coefficient of `2 C₂` is decreasing in `σ`
  set B : ℝ := 19953401 / 15552000 - 43 / 400 * (sigma - 16 / 9) -
    7 / 50 * (8 / 2 - 1) * sigma with hB
  have hB₁ : (19953401 / 15552000 : ℝ) - 43 / 400 * (1952 / 1000 - 16 / 9) -
      7 / 50 * (8 / 2 - 1) * (1952 / 1000) < B := by
    rw [hB]
    nlinarith only [hσ]
  have hB₀ : (0 : ℝ) < (19953401 / 15552000 : ℝ) - 43 / 400 * (1952 / 1000 - 16 / 9) -
      7 / 50 * (8 / 2 - 1) * (1952 / 1000) := by norm_num
  have hprod : (6601 / 10000 : ℝ) * ((19953401 / 15552000 : ℝ) -
      43 / 400 * (1952 / 1000 - 16 / 9) - 7 / 50 * (8 / 2 - 1) * (1952 / 1000)) < C₂ * B := by
    have h1 : 0 < C₂ - 6601 / 10000 := sub_pos.mpr hC₂
    have h2 : 0 < B := hB₀.trans hB₁
    nlinarith only [mul_pos h1 h2, hB₁]
  have hexpand : 2 * C₂ * (19953401 / 15552000 - 43 / 400 * (sigma - 16 / 9)) -
      7 / 50 * ((1 - 1 / 3 : ℝ) * Real.log 2 + (8 / 2 - 1) * 2 * C₂ * sigma) =
      2 * (C₂ * B) - 7 / 50 * (1 - 1 / 3 : ℝ) * Real.log 2 := by
    rw [hB]
    ring
  rw [hexpand]
  nlinarith only [hprod, hlog]

end Lk5H

end Goldbach
