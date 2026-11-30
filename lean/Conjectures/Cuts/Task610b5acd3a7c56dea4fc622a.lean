import Mathlib

namespace Conjectures.Cuts.Task610b5acd3a7c56dea4fc622a_aux

lemma eventually_log_sq_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      (2 : ℝ) * ((1 : ℝ) + Real.log x) ^ (2 : ℕ) ≤ x ^ (1 / 4 : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x‖ ≤ (1 / 4 : ℝ) * ‖x ^ (1 / 16 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (r := (1 / 16 : ℝ)) (by norm_num)).def (c := (1 / 4 : ℝ))
      (by norm_num)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x := Filter.eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hlog0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hrpow0 : (0 : ℝ) ≤ x ^ (1 / 16 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0,
    Real.norm_eq_abs, abs_of_nonneg hrpow0] at hx1
  have hsq : ((1 : ℝ) + Real.log x) ^ (2 : ℕ) ≤ ((1 / 4 : ℝ) * x ^ (1 / 16 : ℝ)) ^ (2 : ℕ) *
      4 := by
    have ha : (1 : ℝ) + Real.log x ≤ 2 * Real.log x := by linarith
    have hb : (0 : ℝ) ≤ (1 : ℝ) + Real.log x := by linarith
    have hc : (1 : ℝ) + Real.log x ≤ (1 / 4 : ℝ) * x ^ (1 / 16 : ℝ) * 2 := by linarith
    have h4 : (2 * Real.log x) ^ (2 : ℕ) ≤ ((1 / 4 : ℝ) * x ^ (1 / 16 : ℝ) * 2) ^ (2 : ℕ) := by
      have : (0 : ℝ) ≤ 2 * Real.log x := by linarith
      exact pow_le_pow_left₀ this (by linarith) 2
    nlinarith [pow_le_pow_left₀ hb ha 2]
  have hrw : ((1 / 4 : ℝ) * x ^ (1 / 16 : ℝ)) ^ (2 : ℕ) * 4 = (1 / 4 : ℝ) * x ^ (1 / 8 : ℝ) := by
    have hp : (x ^ (1 / 16 : ℝ)) ^ (2 : ℕ) = x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num
    calc ((1 / 4 : ℝ) * x ^ (1 / 16 : ℝ)) ^ (2 : ℕ) * 4
        = (1 / 16 : ℝ) * (x ^ (1 / 16 : ℝ)) ^ (2 : ℕ) * 4 := by ring
      _ = (1 / 4 : ℝ) * x ^ (1 / 8 : ℝ) := by rw [hp]; ring
  have hle : x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx3 (by norm_num)
  have h8 : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
  nlinarith

end Conjectures.Cuts.Task610b5acd3a7c56dea4fc622a_aux

theorem Conjectures.Cuts.Task610b5acd3a7c56dea4fc622a :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (2 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ) ≤ ↑x2 ^ (1 / 4 : ℝ) := by
  have h := Conjectures.Cuts.Task610b5acd3a7c56dea4fc622a_aux.eventually_log_sq_le
  have hnat : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) * ((1 : ℝ) + Real.log ↑n) ^ (2 : ℕ) ≤ ↑n ^ (1 / 4 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually h
  exact Filter.eventually_atTop.mp hnat
