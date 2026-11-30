import Mathlib
import Conjectures.Goldbach.HighWeightMajorUpperFromFull

open Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux
open Conjectures.Goldbach.MinorBilinearSupport_aux

namespace Conjectures.Goldbach.BudgetLittleO_aux

/-- For `1 ≤ x` and `0 < δ` the logarithm is bounded by `x ^ δ / δ`.
This is the elementary bound `log x ≤ (x ^ δ - 1) / δ` obtained from
`Real.log_le_sub_one_of_pos` applied to `x ^ δ`. -/
lemma log_le_rpow_div {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  have h2 : Real.log x * δ ≤ x ^ δ - 1 := by
    rw [mul_comm (Real.log x) δ, ← Real.log_rpow hxpos δ]
    exact h1
  rw [le_div_iff₀ hδ]
  linarith

/-- The integer logarithm in base `2` of `n + 2` is at most `4 * log n` for `2 ≤ n`. -/
lemma natLog_two_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogb : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Real.natLog_le_logb (n + 2) 2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hn2 : (n : ℝ) + 2 ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ) + 2) hn2
    rw [Real.log_mul (ne_of_gt hnpos) (ne_of_gt hnpos)] at h
    linarith
  have hlogb_eq : Real.logb 2 ((n + 2 : ℕ) : ℝ) = Real.log ((n : ℝ) + 2) / Real.log 2 := by
    rw [← Real.log_div_log]
    push_cast
    rfl
  rw [hlogb_eq] at hlogb
  have hdiv : Real.log ((n : ℝ) + 2) / Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
    calc Real.log ((n : ℝ) + 2) / Real.log 2
        ≤ 2 * Real.log (n : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2pos)
      _ ≤ 4 * Real.log (n : ℝ) := by
          rw [div_le_iff₀ hlog2pos]
          have h1 : 2 * Real.log (n : ℝ) = 4 * Real.log (n : ℝ) * (1 / 2) := by ring
          have h2 : 4 * Real.log (n : ℝ) * (1 / 2) ≤ 4 * Real.log (n : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2 (by linarith)
          linarith
  linarith

/-- The major-arc height cutoff of `WeightArcSplit` is at most `16 * (log n) ^ 2` for `2 ≤ n`.
The cutoff `Conjectures.Goldbach.MinorBilinearSupport_aux.Q` used by the budgets of
`HighWeightMajorUpperFromFull` has the same defining body, so this bound applies to it as well. -/
lemma Q_le {n : ℕ} (hn : 2 ≤ n) :
    (Conjectures.Goldbach.WeightArcSplit_aux.Q n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
  have h := natLog_two_le hn
  have h0 : (0 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold Conjectures.Goldbach.WeightArcSplit_aux.Q
  push_cast
  calc ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤ (4 * Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = 16 * (Real.log (n : ℝ)) ^ 2 := by ring

set_option maxHeartbeats 1600000 in
/-- For `3 ≤ n` and a cutoff `K + 1 ≤ n ^ (1 / 3)` the total budget is at most
`5129 * n ^ (2 / 3) * (log n) ^ 6`. -/
lemma budget_le {n K : ℕ} (hn : 3 ≤ n) (hK : (K + 1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)) :
    budgetMaj n K + budgetConv n K + budgetMin n K ≤
      5129 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hQ : (Q n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := Q_le (by omega)
  have hQ0 : 0 ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
  have hc_le_N : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hc_le_23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hF : 4 * (Q n : ℝ) ^ 2 / (n : ℝ) ≤ 1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) := by
    have hQ2 : (Q n : ℝ) ^ 2 ≤ (16 * Real.log (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
    have h4 : 4 * (Q n : ℝ) ^ 2 ≤ 4 * (16 * Real.log (n : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hQ2 (by norm_num)
    have h5 : 4 * (16 * Real.log (n : ℝ) ^ 2) ^ 2 = 1024 * (Real.log (n : ℝ)) ^ 4 := by ring
    rw [h5] at h4
    exact div_le_div_of_nonneg_right h4 (le_of_lt hnpos)
  have hA : (n + 1 : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlog0
    linarith
  have hA0 : 0 ≤ (n + 1 : ℝ) * Real.log (n : ℝ) := by positivity
  have hB : (K + 1 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hK hlog0
  have hB0 : 0 ≤ (K + 1 : ℝ) * Real.log (n : ℝ) := by positivity
  have hAB : ((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ)) ≤
      (2 * (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul hA hB hB0 (le_trans hA0 hA)
  have hterm1 : 2 * ((4 * (Q n : ℝ) ^ 2 / (n : ℝ)) *
      (((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ)))) ≤
      2 * ((1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
        ((2 * (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul hF hAB (by positivity) (by positivity)
  have ht1 : 2 * ((1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
        ((2 * (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)))) =
      4096 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by
    field_simp
    ring
  have hterm2 : (4 * (Q n : ℝ) ^ 2 / (n : ℝ)) * (((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2) ≤
      (1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
        (((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul hF (pow_le_pow_left₀ hB0 hB 2) (by positivity) (by positivity)
  have ht2 : (1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
        (((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2) =
      1024 * (Real.log (n : ℝ)) ^ 6 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (n : ℝ)) := by ring
  have hc2_le : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := by
      calc ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hc_le_N hc
        _ = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) := by ring
    have h2 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (n : ℝ) ≤
        ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hnpos)
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ)) / (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_div_cancel_right₀ _ (ne_of_gt hnpos)
    exact le_trans h2 (le_trans (le_of_eq h3) hc_le_23)
  have hterm2' : (1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
        (((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2) ≤
      1024 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by
    rw [ht2]
    calc 1024 * (Real.log (n : ℝ)) ^ 6 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (n : ℝ))
        ≤ 1024 * (Real.log (n : ℝ)) ^ 6 * (n : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hc2_le (by positivity)
      _ = 1024 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by ring
  have hmaj : budgetMaj n K ≤ 5120 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by
    have ht1' : 2 * ((1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
          ((2 * (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)))) ≤
        4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by
      rw [ht1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_le_23 (by norm_num)) (by positivity)
    calc budgetMaj n K
        ≤ 2 * ((1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
            ((2 * (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)))) +
          (1024 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) *
            (((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2) := by
          unfold budgetMaj
          exact add_le_add hterm1 hterm2
      _ ≤ 4096 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 +
          1024 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := add_le_add ht1' hterm2'
      _ = 5120 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by ring
  have hs1 : Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (n + 1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have h2 : (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hnpos),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    have h3 : (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2 =
        4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      calc (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2
          = 4 * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
        _ = 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hsq]
    linarith
  have hs2 : Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      (n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have hsq : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hnpos),
        show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num]
    have h2 : ((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)) ^ 2 =
        (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      calc ((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)) ^ 2
          = ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
        _ = (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hsq]
    linarith
  have hmul12 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hnpos, show (1 / 2 : ℝ) + 1 / 6 = 2 / 3 by norm_num]
  have hconv : budgetConv n K ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    unfold budgetConv
    calc 2 * (Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
          Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2))
        ≤ 2 * ((2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) *
          ((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          calc 2 * ((2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) *
                ((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)))
              = 4 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) *
                (Real.log (n : ℝ)) ^ 2 := by ring
            _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hmul12]
  have hmin : budgetMin n K ≤ 5 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    unfold budgetMin
    have hB2 : ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤
        ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have hsq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hnpos),
        show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
    have hB2' : ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 =
        (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      calc ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2
          = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
        _ = (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hsq]
    have hcross : 2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2)) ≤
        2 * (((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul hs2 hs1 (Real.sqrt_nonneg _) (by positivity)
    have hcross' : 2 * (((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))) =
        4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      calc 2 * (((n : ℝ) ^ (1 / 6 : ℝ) * Real.log (n : ℝ)) *
            (2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)))
          = 4 * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            rw [mul_comm ((n : ℝ) ^ (1 / 6 : ℝ)) ((n : ℝ) ^ (1 / 2 : ℝ)), hmul12]
    linarith
  have hL2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 6 :=
    pow_le_pow_right₀ hlog (by norm_num)
  have h9 : 9 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      9 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 :=
    mul_le_mul_of_nonneg_left hL2 (by positivity)
  calc budgetMaj n K + budgetConv n K + budgetMin n K
      ≤ 5120 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 +
          4 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 +
          5 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        linarith [hmaj, hconv, hmin]
    _ = 5120 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 +
          9 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
    _ ≤ 5120 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 +
          9 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := add_le_add le_rfl h9
    _ = 5129 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 := by ring

/-- The total budget is `o(n)` along cutoffs `K + 1 ≤ n ^ (1 / 3)`: for every `0 < ε` there is
a threshold `N` beyond which the three budgets together are at most `ε * n`. -/
lemma total_budget_little_o (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n K : ℕ, N ≤ n → (K + 1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      budgetMaj n K + budgetConv n K + budgetMin n K ≤ ε * (n : ℝ) := by
  have htend : Filter.Tendsto (fun x : ℝ => x ^ (-(4 / 21) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hpos : 0 < ε / (5129 * 42 ^ 6) := by positivity
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have htend' : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(4 / 21) : ℝ))
      Filter.atTop (nhds 0) := htend.comp hnat
  have hev' : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(4 / 21) : ℝ) < ε / (5129 * 42 ^ 6) :=
    (tendsto_order.mp htend').2 (ε / (5129 * 42 ^ 6)) hpos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev'
  refine ⟨max N₀ 3, ?_⟩
  intro n K hn hK
  have hn3 : 3 ≤ n := le_trans (le_max_right N₀ 3) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 3) hn
  have hb := budget_le (n := n) (K := K) hn3 hK
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log (n : ℝ) ≤ 42 * (n : ℝ) ^ (1 / 42 : ℝ) := by
    have h := log_le_rpow_div (by norm_num : (0 : ℝ) < 1 / 42) hn1
    rw [div_eq_mul_inv, show (1 / 42 : ℝ)⁻¹ = 42 by norm_num,
      mul_comm ((n : ℝ) ^ (1 / 42 : ℝ)) 42] at h
    exact h
  have hlog6 : (Real.log (n : ℝ)) ^ 6 ≤ (42 * (n : ℝ) ^ (1 / 42 : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (Real.log_nonneg hn1) hlog 6
  have h42 : (42 * (n : ℝ) ^ (1 / 42 : ℝ)) ^ 6 = 42 ^ 6 * (n : ℝ) ^ (1 / 7 : ℝ) := by
    have hsq : ((n : ℝ) ^ (1 / 42 : ℝ)) ^ 6 = (n : ℝ) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos),
        show (1 / 42 : ℝ) * ((6 : ℕ) : ℝ) = 1 / 7 by norm_num]
    calc (42 * (n : ℝ) ^ (1 / 42 : ℝ)) ^ 6
        = 42 ^ 6 * ((n : ℝ) ^ (1 / 42 : ℝ)) ^ 6 := by ring
      _ = 42 ^ 6 * (n : ℝ) ^ (1 / 7 : ℝ) := by rw [hsq]
  have h23_17 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 7 : ℝ) = (n : ℝ) ^ (17 / 21 : ℝ) := by
    rw [← Real.rpow_add hnpos, show (2 / 3 : ℝ) + 1 / 7 = 17 / 21 by norm_num]
  have hn17 : (n : ℝ) ^ (17 / 21 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(4 / 21) : ℝ) := by
    have h' : (n : ℝ) ^ (-(4 / 21) : ℝ) = (n : ℝ) ^ (17 / 21 : ℝ) / (n : ℝ) := by
      have h := Real.rpow_sub_one (ne_of_gt hnpos) (17 / 21 : ℝ)
      rw [show (17 / 21 : ℝ) - 1 = -(4 / 21) by norm_num] at h
      exact h
    calc (n : ℝ) ^ (17 / 21 : ℝ) = (n : ℝ) ^ (17 / 21 : ℝ) * (n : ℝ) / (n : ℝ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hnpos)]
      _ = (n : ℝ) * ((n : ℝ) ^ (17 / 21 : ℝ) / (n : ℝ)) := by ring
      _ = (n : ℝ) * (n : ℝ) ^ (-(4 / 21) : ℝ) := by rw [← h']
  have hsmall : (n : ℝ) ^ (-(4 / 21) : ℝ) < ε / (5129 * 42 ^ 6) := hN₀ n hnN
  have hmain : 5129 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6 ≤ ε * (n : ℝ) := by
    calc 5129 * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 6
        ≤ 5129 * (n : ℝ) ^ (2 / 3 : ℝ) * (42 ^ 6 * (n : ℝ) ^ (1 / 7 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← h42]
          exact hlog6
      _ = 5129 * 42 ^ 6 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 7 : ℝ)) := by ring
      _ = 5129 * 42 ^ 6 * (n : ℝ) ^ (17 / 21 : ℝ) := by rw [h23_17]
      _ = 5129 * 42 ^ 6 * ((n : ℝ) * (n : ℝ) ^ (-(4 / 21) : ℝ)) := by rw [hn17]
      _ ≤ 5129 * 42 ^ 6 * ((n : ℝ) * (ε / (5129 * 42 ^ 6))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (le_of_lt hsmall) (le_of_lt hnpos)
      _ = ε * (n : ℝ) := by
          have hC : (5129 * 42 ^ 6 : ℝ) ≠ 0 := by norm_num
          calc 5129 * 42 ^ 6 * ((n : ℝ) * (ε / (5129 * 42 ^ 6)))
              = 5129 * 42 ^ 6 * ((n : ℝ) * ε) / (5129 * 42 ^ 6) := by ring
            _ = (n : ℝ) * ε := mul_div_cancel_left₀ _ hC
            _ = ε * (n : ℝ) := by ring
  linarith

end Conjectures.Goldbach.BudgetLittleO_aux

/-- The three truncation budgets of `HighWeightMajorUpperFromFull` are `o(n)` for cutoffs up to
the cube root of `n`. -/
theorem Conjectures.Goldbach.BudgetLittleO :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n K : ℕ, N ≤ n → (K + 1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      budgetMaj n K + budgetConv n K + budgetMin n K ≤ ε * (n : ℝ) := by
  intro ε hε
  exact Conjectures.Goldbach.BudgetLittleO_aux.total_budget_little_o ε hε
