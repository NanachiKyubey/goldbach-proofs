import GoldbachBridge.GoldbachRoughRows
import Mathlib.Data.Nat.Totient

namespace GoldbachBridge.RoughReflection

open Finset

private theorem prime_ratio_product_le_card (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p : ℝ)/((p-1 : ℕ) : ℝ)) ≤ (s.card : ℝ)+1 := by
  induction s using induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp := hs p (mem_insert_self ..)
    have hprev : ∀ x ∈ s, 2 ≤ x := fun x hx => hs x (mem_insert_of_mem hx)
    have hpnot : p ∉ s := fun h => (hmax p h).false
    have hsub : s ⊆ Ico 2 p := fun x hx => mem_Ico.mpr ⟨hprev x hx,hmax x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hsize : (s.card : ℝ)+2 ≤ p := by exact_mod_cast (show s.card+2 ≤ p by omega)
    have hpred : (0 : ℝ) < ((p-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [prod_insert hpnot, card_insert_of_notMem hpnot, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (p : ℝ)/((p-1 : ℕ) : ℝ)*(s.card+1) :=
        mul_le_mul_of_nonneg_left (ih hprev) (div_nonneg (Nat.cast_nonneg _) hpred.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpred, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        nlinarith only [hsize]

/-- The reciprocal totient density is at most one plus the number of
distinct prime divisors. Sorting the Euler factors gives a telescoping majorant. -/
theorem totient_ratio_le_primeFactors_card {n : ℕ} (hn : 0 < n) :
    (n : ℝ)/n.totient ≤ (n.primeFactors.card : ℝ)+1 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).two_le
  have hden : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ) :=
    prod_pos fun p h => Nat.cast_pos.mpr (by have := hp p h; omega)
  have hφ : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have heuler : (n.totient : ℝ)*(∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ)*∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      congrArg ((↑) : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℝ)/((p-1 : ℕ) : ℝ) := by
      rw [prod_div_distrib, div_eq_div_iff hφ.ne' hden.ne']
      linarith only [heuler]
    _ ≤ _ := prime_ratio_product_le_card _ hp

/-- Each distinct prime factor contributes at least a factor of two to the integer. -/
theorem primeFactors_card_mul_log_two_le {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ)*Real.log 2 ≤ Real.log n := by
  have hprod : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    pow_card_le_prod _ _ 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow := hprod.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hreal : (2 : ℝ)^n.primeFactors.card ≤ n := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal

/-- Uniform bound for the unit-class prime density on the reflected central
summand. Both the totient and the logarithm have positive arguments here. -/
theorem central_prime_unit_model_le {Y m : ℕ} (hY : 12 ≤ Y) (hm : m ∈ central Y) :
    (Y : ℝ)/Y.totient/Real.log (Y-m : ℕ) ≤ 5 := by
  have hYpos : 0 < Y := by omega
  have hr := (central_reflect Y m hm).2
  have hthird : Y ≤ 3*(Y-m) := (mem_filter.mp hr).2.1
  have hfour : (2 : ℝ)^2 ≤ ↑(Y-m : ℕ) := by
    norm_num
    exact_mod_cast (show 4 ≤ Y-m by omega)
  have hlog₄ := Real.log_le_log (by positivity) hfour
  rw [Real.log_pow, Nat.cast_ofNat] at hlog₄
  have hone : 1 ≤ Real.log (Y-m : ℕ) := by linarith only [hlog₄,Real.log_two_gt_d9]
  have hL : 0 < Real.log (Y-m : ℕ) := by linarith
  have hcard := primeFactors_card_mul_log_two_le hYpos
  have hhalf : (1 : ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hsmall := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg Y.primeFactors.card)
  apply (div_le_iff₀ hL).mpr
  linarith only [totient_ratio_le_primeFactors_card hYpos,hsmall,hcard,
    central_log_le_twice hY hr,hone]

end GoldbachBridge.RoughReflection
