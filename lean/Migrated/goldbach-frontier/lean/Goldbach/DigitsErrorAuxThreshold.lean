import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsErrorAuxThreshold: the numerical facts behind `g ≥ 10^5`

Pure real analysis for `dg_threshold` (module M3).  Put `y = x^{1/4}` (`x = g`), so
`x = y⁴`, `x^{3/4} = y³`, `log x = 4 log y`.

* (i) `y³ (4 + 4 log y) < y⁴ - 1` for `y ≥ 17.7`: the tangent line `log y ≤ log 20 + y/20 - 1`
  and `log 20 ≤ 3.03` give `4 + 4 log y ≤ 12.12 + y/5`;
* (ii) follows from (i): `x M / (x - 1) < y`, so its square is `< y² ≤ y³ = x^{3/4}`;
* (iii) `x^{99/100} ≤ x - 1`: with `z = x^{1/100}` (`z ≥ 1.12` since `1.12^100 < 10^5`),
  `z^100 - z^99 = z^99 (z - 1) ≥ (1 + 99 (z - 1)) (z - 1) ≥ 1` (Bernoulli).

The theorem `Goldbach.DigitsError.threshold_real` is stated for a real `x ≥ 10^5`;
`Goldbach.dg_threshold_of` (in `Goldbach.DigitsError`) specializes it to `x = (g : ℝ)`.
-/

namespace Goldbach

namespace DigitsError

/-- `log 20 ≤ 3.03`. -/
lemma log_twenty_le : Real.log 20 ≤ 3.03 := by
  have hlog2 := Real.log_two_lt_d9
  have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    linarith
  have h : Real.log 20 = 4 * Real.log 2 + Real.log (5 / 4) := by
    have e20 : (20 : ℝ) = 2 ^ 4 * (5 / 4) := by norm_num
    rw [e20, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [h]
  norm_num at hlog2 ⊢
  linarith

/-- The tangent line of `log` at `20`: `log y ≤ 3.03 + y/20 - 1`. -/
lemma log_le_tangent {y : ℝ} (hy : 0 < y) : Real.log y ≤ 3.03 + y / 20 - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / 20 by positivity)
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have := log_twenty_le
  linarith

/-- (i) in terms of `y = x^{1/4}`. -/
lemma core_i {y : ℝ} (hy : 17.7 ≤ y) : y ^ 3 * (4 + 4 * Real.log y) < y ^ 4 - 1 := by
  have hy0 : 0 < y := by linarith
  have hlog := log_le_tangent hy0
  have h3 : 0 < y ^ 3 := by positivity
  have h31 : 1 ≤ y ^ 3 := one_le_pow₀ (by linarith)
  have h1 : y ^ 3 * (4 + 4 * Real.log y) ≤ y ^ 3 * (12.12 + y / 5) := by
    apply mul_le_mul_of_nonneg_left _ h3.le
    linarith
  have h4 : 2.04 ≤ 0.8 * y - 12.12 := by linarith
  have h5 : y ^ 3 * 2.04 ≤ y ^ 3 * (0.8 * y - 12.12) := mul_le_mul_of_nonneg_left h4 h3.le
  have h6 : y ^ 3 * (12.12 + y / 5) = y ^ 4 - 1 - (y ^ 3 * (0.8 * y - 12.12) - 1) := by ring
  linarith

/-- Fourth powers: `x = y^4`, `x^{3/4} = y^3` for `y = x^{1/4}`. -/
lemma rpow_quarter_pow4 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rpow_quarter_pow3 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rpow_hundredth_pow100 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 100 : ℝ)) ^ 100 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rpow_hundredth_pow99 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 100 : ℝ)) ^ 99 = x ^ (99 / 100 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `y = x^{1/4} ≥ 17.7` once `x ≥ 10^5` (`17.7⁴ < 10^5`). -/
lemma quarter_ge {x : ℝ} (hx : 100000 ≤ x) : 17.7 ≤ x ^ (1 / 4 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h4 := rpow_quarter_pow4 hx0
  by_contra hcon
  replace hcon := not_le.mp hcon
  have h0 : (0 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0 _
  have := pow_lt_pow_left₀ hcon h0 (by norm_num : (4 : ℕ) ≠ 0)
  rw [h4] at this
  norm_num at this
  linarith

/-- `z = x^{1/100} ≥ 1.12` once `x ≥ 10^5` (`1.12^100 < 10^5`). -/
lemma hundredth_ge {x : ℝ} (hx : 100000 ≤ x) : 1.12 ≤ x ^ (1 / 100 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h100 := rpow_hundredth_pow100 hx0
  by_contra hcon
  replace hcon := not_le.mp hcon
  have h0 : (0 : ℝ) ≤ x ^ (1 / 100 : ℝ) := Real.rpow_nonneg hx0 _
  have := pow_lt_pow_left₀ hcon h0 (by norm_num : (100 : ℕ) ≠ 0)
  rw [h100] at this
  norm_num at this
  linarith

/-- The three inequalities of `dg_threshold`, for a real `x ≥ 10^5` (`M(x) = 4 + log x`). -/
theorem threshold_real {x : ℝ} (hx : 100000 ≤ x) :
    x ^ (3 / 4 : ℝ) * (4 + Real.log x) < x - 1 ∧
    (x * (4 + Real.log x) / (x - 1)) ^ 2 < x ^ (3 / 4 : ℝ) ∧
    x ^ (99 / 100 : ℝ) ≤ x - 1 := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hD : 0 < x - 1 := by linarith
  -- the fourth root
  set y : ℝ := x ^ (1 / 4 : ℝ) with hy
  have hy4 : y ^ 4 = x := rpow_quarter_pow4 hx0
  have hy3 : y ^ 3 = x ^ (3 / 4 : ℝ) := rpow_quarter_pow3 hx0
  have hy17 : 17.7 ≤ y := quarter_ge hx
  have hy0 : 0 < y := by linarith
  have hlogx : Real.log x = 4 * Real.log y := by
    conv_lhs => rw [← hy4]
    rw [Real.log_pow]
    norm_num
  have hi : y ^ 3 * (4 + Real.log x) < x - 1 := by
    rw [hlogx, ← hy4]
    exact core_i hy17
  refine ⟨?_, ?_, ?_⟩
  · rw [← hy3]
    exact hi
  · -- (ii): `x M / (x - 1) < y`, so the square is `< y^2 ≤ y^3`
    have hM : 0 < 4 + Real.log x := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      linarith
    have hlt : x * (4 + Real.log x) / (x - 1) < y := by
      rw [div_lt_iff₀ hD]
      have h1 : y * (y ^ 3 * (4 + Real.log x)) < y * (x - 1) := mul_lt_mul_of_pos_left hi hy0
      have h2 : x * (4 + Real.log x) = y * (y ^ 3 * (4 + Real.log x)) := by
        rw [← hy4]
        ring
      rw [h2]
      exact h1
    have hnn : 0 ≤ x * (4 + Real.log x) / (x - 1) := by positivity
    calc (x * (4 + Real.log x) / (x - 1)) ^ 2 < y ^ 2 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      _ ≤ y ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = x ^ (3 / 4 : ℝ) := hy3
  · -- (iii)
    set z : ℝ := x ^ (1 / 100 : ℝ) with hz
    have hz100 : z ^ 100 = x := rpow_hundredth_pow100 hx0
    have hz99 : z ^ 99 = x ^ (99 / 100 : ℝ) := rpow_hundredth_pow99 hx0
    have hz12 : 1.12 ≤ z := hundredth_ge hx
    have hbern : 1 + ((99 : ℕ) : ℝ) * (z - 1) ≤ (1 + (z - 1)) ^ 99 :=
      one_add_mul_le_pow (by linarith) 99
    have hzz : (1 + (z - 1)) = z := by ring
    rw [hzz] at hbern
    have hb : 12.88 ≤ z ^ 99 := by
      push_cast at hbern
      linarith
    have hz1 : 0.12 ≤ z - 1 := by linarith
    have hprod : 1 ≤ z ^ 99 * (z - 1) := by nlinarith
    have hrel : z ^ 100 = z ^ 99 * z := by ring
    rw [← hz99, ← hz100]
    nlinarith

end DigitsError

end Goldbach
