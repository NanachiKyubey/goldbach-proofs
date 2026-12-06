import Goldbach.PowerSavingDefs
import Goldbach.PointSieve

/-!
# Elementary bounds for the finite-grid power saving

The logarithmic estimate absorbs constants and log powers. The divisor threshold
is uniform over the positive integers up to `4 * X`. The interval estimate
transfers the Dirichlet block bounds by translation.
-/

namespace Goldbach

open Finset Filter

/-- A fixed constant and logarithmic power fit into any positive real power of `X`. -/
theorem ps_log_budget_of : ps_log_budget := by
  intro C h n hh
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hh).const_mul_left
    (|C| * (3 : ℝ) ^ n)).bound (show (0 : ℝ) < 1 by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hsmall.natCast_atTop.and hlog.natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hsmallX, hlogX⟩ := hX₀ X ((le_max_right _ _).trans hX)
  change 1 ≤ Real.log (x X) at hlogX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hlog0 : 0 ≤ Real.log (x X) := zero_le_one.trans hlogX
  have hL0 : 0 ≤ L X := by
    unfold L
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx1]))
  have hL : L X ≤ 3 * Real.log (x X) := by
    rw [L, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    linarith only [hlogX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change ‖(|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ (n : ℝ)‖ ≤ 1 * ‖x X ^ h‖ at hsmallX
  rw [Real.rpow_natCast, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg C) (by positivity)) (pow_nonneg hlog0 n)),
    one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le h)] at hsmallX
  calc
    |C| * L X ^ n ≤ |C| * (3 * Real.log (x X)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL n) (abs_nonneg C)
    _ = (|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ x X ^ h := hsmallX

/-- A single threshold bounds divisors and all ordered factorization counts through length eight. -/
theorem ps_divisor_budget_of : ps_divisor_budget := by
  intro p
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  have hk : 28 / ξ p ≤ (kdiv p : ℝ) := Nat.le_ceil _
  have hk0 : 0 < (kdiv p : ℝ) := (div_pos (by norm_num) hξ).trans_le hk
  let exponent : ℝ := 7 / (kdiv p : ℝ)
  have hexponent0 : 0 < exponent := div_pos (by norm_num) hk0
  have hexponent : exponent ≤ ξ p / 4 := by
    apply (div_le_iff₀ hk0).2
    nlinarith only [(div_le_iff₀ hξ).mp hk]
  have hroot : (kdiv p : ℝ) * exponent = 7 := mul_div_cancel₀ 7 hk0.ne'
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_le (kdiv p)
  let A : ℝ := (4 * C) ^ exponent
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  obtain ⟨X₀, hX₀, hbudget⟩ := ps_log_budget_of A (ξ p / 4) 0 (by positivity)
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX n hn hnX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hn0 : n ≠ 0 := by omega
  have hnX' : (n : ℝ) ≤ 4 * x X := by
    change (n : ℝ) ≤ 4 * (X : ℝ)
    exact_mod_cast hnX
  have hA := hbudget X hX
  rw [pow_zero, mul_one, abs_of_nonneg hA0] at hA
  have hcount : (n.divisors.card : ℝ) ^ (7 : ℕ) ≤ x X ^ (ξ p / 2) := by
    calc
      (n.divisors.card : ℝ) ^ (7 : ℕ) = ((n.divisors.card : ℝ) ^ kdiv p) ^ exponent := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), hroot, Real.rpow_ofNat]
      _ ≤ (C * (4 * x X)) ^ exponent :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _)
          ((hbound n hn0).trans (mul_le_mul_of_nonneg_left hnX' hC.le)) hexponent0.le
      _ = A * x X ^ exponent := by
        dsimp [A]
        rw [← mul_assoc, mul_comm C (4 : ℝ), Real.mul_rpow (by positivity) hx0.le]
      _ ≤ x X ^ (ξ p / 4) * x X ^ (ξ p / 4) :=
        mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hx1 hexponent)
          (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
      _ = x X ^ (ξ p / 2) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  have hdivisors : 1 ≤ (n.divisors.card : ℝ) :=
    Nat.one_le_cast.mpr (one_le_card.mpr (Nat.nonempty_divisors.mpr hn0))
  constructor
  · calc
      (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (n.divisors.card : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ hdivisors (by norm_num)
      _ ≤ x X ^ (ξ p / 2) := hcount
      _ ≤ Dv X p := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hξ])
  · intro j hj₁ hj₈
    have hfac : (orderedFactorizations j n).card ≤ n.divisors.card ^ (j - 1) := by
      rw [← zeta_pow_apply_eq_card_orderedFactorizations]
      exact zeta_pow_apply_le_card_divisors_pow j n hj₁
    calc
      ((orderedFactorizations j n).card : ℝ) ≤ (n.divisors.card : ℝ) ^ (j - 1) := by
        exact_mod_cast hfac
      _ ≤ (n.divisors.card : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ hdivisors (by omega)
      _ ≤ _ := hcount

private lemma intervalGeom_eq_mul_dirBlock (lo : ℤ) (length : ℕ) (y : ℝ) :
    intervalGeom lo length y = e (((lo : ℝ) - length) * y) * dirBlock length y := by
  unfold intervalGeom dirBlock
  rw [Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast,
    sum_Ico_eq_sum_range, two_mul, Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [← Fourier.e_add]
  congr 1
  push_cast
  ring

/-- The translated block keeps both the length and reciprocal-distance bounds. -/
theorem ps_interval_geom_of : ps_interval_geom := by
  intro lo length y
  rw [intervalGeom_eq_mul_dirBlock, norm_mul, Exc.norm_e, one_mul]
  refine ⟨dirBlock_norm_le length y, ?_⟩
  intro hy
  have hne : y - (round y : ℝ) ≠ 0 := abs_pos.mp hy
  exact dirBlock_norm_le_inv length y hne

end Goldbach
