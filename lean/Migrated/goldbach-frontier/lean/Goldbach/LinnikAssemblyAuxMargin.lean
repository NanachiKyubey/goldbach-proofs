import Goldbach.LinnikDefs

/-!
# Module H, part 1: the numerical margin

`margin = 2 C₂ mainFloor - H · pairConstant` exceeds `1/200`. The proof is exact rational
arithmetic using `6601/10000 < C₂` and `log 2 < 694/1000` from `lk_twin` and
`σ < 1952/1000` from `lk_order_sum`. As a function of `σ` the margin is decreasing, so the
upper bound for `σ` suffices; no upper bound for `C₂` and no sign of `σ` is needed.
-/

namespace Goldbach

open Linnik

/-- The normalized margin exceeds `1/200`. -/
theorem lk_margin_of (htwin : lk_twin) (hsum : lk_order_sum) : lk_margin := by
  obtain ⟨-, hC₂, -, hlog⟩ := htwin
  obtain ⟨-, hσ⟩ := hsum
  unfold lk_margin margin mainFloor pairConstant height Cs C₁ jointMin linear bias
  -- the coefficient of `2 C₂` is decreasing in `σ`
  set B : ℝ := 66924869 / 60750000 - (3362 / 15625 + 1 / 250) * (sigma - 16 / 9) -
    (3362 / 15625 - 1 / 250) * (67814 / 10000 / 2 - 1) * sigma with hB
  have hB₁ : (66924869 / 60750000 : ℝ) - (3362 / 15625 + 1 / 250) * (1952 / 1000 - 16 / 9) -
      (3362 / 15625 - 1 / 250) * (67814 / 10000 / 2 - 1) * (1952 / 1000) < B := by
    rw [hB]
    nlinarith only [hσ]
  have hB₀ : (0 : ℝ) < (66924869 / 60750000 : ℝ) -
      (3362 / 15625 + 1 / 250) * (1952 / 1000 - 16 / 9) -
      (3362 / 15625 - 1 / 250) * (67814 / 10000 / 2 - 1) * (1952 / 1000) := by norm_num
  have hprod : (6601 / 10000 : ℝ) * ((66924869 / 60750000 : ℝ) -
      (3362 / 15625 + 1 / 250) * (1952 / 1000 - 16 / 9) -
      (3362 / 15625 - 1 / 250) * (67814 / 10000 / 2 - 1) * (1952 / 1000)) < C₂ * B := by
    have h1 : 0 < C₂ - 6601 / 10000 := sub_pos.mpr hC₂
    have h2 : 0 < B := hB₀.trans hB₁
    nlinarith only [mul_pos h1 h2, hB₁]
  have hexpand : 2 * C₂ * (66924869 / 60750000 - (3362 / 15625 + 1 / 250) * (sigma - 16 / 9)) -
      (3362 / 15625 - 1 / 250) * ((1 - 1 / 3 : ℝ) * Real.log 2 +
        (67814 / 10000 / 2 - 1) * 2 * C₂ * sigma) =
      2 * (C₂ * B) - (3362 / 15625 - 1 / 250) * (1 - 1 / 3 : ℝ) * Real.log 2 := by
    rw [hB]
    ring
  rw [hexpand]
  nlinarith only [hprod, hlog]

end Goldbach
