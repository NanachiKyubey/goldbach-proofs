import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

private theorem div_le_factorization_factorial (Y : ℕ) {p : ℕ} (hp : p.Prime) :
    Y / p ≤ Y.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p Y < Nat.log p Y + 2 by omega)]
  simpa using single_le_sum (f := fun i : ℕ => Y / p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p Y + 2) by simp)

/-- Counting multiples of each prime in the factorial gives a weighted bound
with explicit constant, uniform in the endpoint. -/
theorem prime_log_div_sum_le (Y : ℕ) :
    (∑ p ∈ Nat.primesLE Y, Real.log p / p) ≤ 2 * Real.log Y := by
  rcases eq_or_ne Y 0 with rfl | hY
  · simp
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast Nat.pos_of_ne_zero hY
  have hsub : Nat.primesLE Y ⊆ Y.factorial.factorization.support := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, Nat.dvd_factorial hprime.pos hle, Y.factorial_ne_zero⟩
  have hfac : (∑ p ∈ Nat.primesLE Y, (Y.factorial.factorization p : ℝ) * Real.log p)
      ≤ Real.log Y.factorial := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlog : Real.log Y.factorial ≤ (Y : ℝ) * Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Y.factorial_pos)
      (by exact_mod_cast Y.factorial_le_pow)
  apply le_of_mul_le_mul_left (a := (Y : ℝ)) _ hYpos
  calc
    (Y : ℝ) * (∑ p ∈ Nat.primesLE Y, Real.log p / p) =
        ∑ p ∈ Nat.primesLE Y, ((Y : ℝ) / p) * Real.log p := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ p ∈ Nat.primesLE Y, 2 * ((Y.factorial.factorization p : ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
      have hq : 1 ≤ Y / p := Nat.div_pos hle hprime.pos
      have hN : Y ≤ 2 * (Y / p) * p := calc
        Y ≤ Y / p * p + p := (Nat.lt_div_mul_add hprime.pos).le
        _ ≤ Y / p * p + Y / p * p :=
          Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right p hq) _
        _ = _ := by ring
      have hreal : (Y : ℝ) / p ≤ 2 * (Y / p : ℕ) := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hprime.pos)).mpr
        exact_mod_cast hN
      have hexp : ((Y / p : ℕ) : ℝ) ≤ Y.factorial.factorization p :=
        Nat.cast_le.mpr (div_le_factorization_factorial Y hprime)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hreal.trans (by linarith)) (Real.log_natCast_nonneg _)
    _ = 2 * ∑ p ∈ Nat.primesLE Y, (Y.factorial.factorization p : ℝ) * Real.log p :=
      (mul_sum ..).symm
    _ ≤ 2 * ((Y : ℝ) * Real.log Y) := by linarith
    _ = _ := by ring

/-- Primes at least a fixed power of the endpoint have bounded reciprocal sum. -/
theorem rough_prime_reciprocals_le (Y : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (∑ p ∈ (Nat.primesLE Y).filter (fun p : ℕ => Real.log Y ≤ K * Real.log p),
      1 / (p : ℝ)) ≤ 2 * K := by
  by_cases hY : 1 < Y
  · have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
    let S := (Nat.primesLE Y).filter (fun p : ℕ => Real.log Y ≤ K * Real.log p)
    change (∑ p ∈ S, 1 / (p : ℝ)) ≤ 2 * K
    apply le_of_mul_le_mul_left (a := Real.log Y) _ hlog
    calc
      Real.log Y * (∑ p ∈ S, 1 / (p : ℝ)) = ∑ p ∈ S, Real.log Y / p := by
        simp [mul_sum, div_eq_mul_inv]
      _ ≤ ∑ p ∈ S, (K * Real.log p) / p := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_right (mem_filter.mp hp).2 (Nat.cast_nonneg _)
      _ = K * ∑ p ∈ S, Real.log p / p := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ K * ∑ p ∈ Nat.primesLE Y, Real.log p / p :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => by positivity)) hK
      _ ≤ K * (2 * Real.log Y) := mul_le_mul_of_nonneg_left (prime_log_div_sum_le Y) hK
      _ = _ := by ring
  · have hsmall : Y = 0 ∨ Y = 1 := by omega
    rcases hsmall with rfl | rfl <;> simp <;> linarith

/-- A lower bound on the logarithms of a set of primes turns Chebyshev's bound
for their log sum into a uniform count below any real endpoint. -/
theorem rough_prime_window_card {S : Finset ℕ} {L K T : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hT : 0 ≤ T)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ L ≤ K * Real.log p) :
    ((S.filter (fun p : ℕ => (p : ℝ) ≤ T)).card : ℝ) ≤ 2 * K * T / L := by
  let P := S.filter (fun p : ℕ => (p : ℝ) ≤ T)
  have hsub : P ⊆ Nat.primesLE ⌊T⌋₊ := by
    intro p hp
    obtain ⟨hmem,hbound⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hT).mpr hbound, (hS p hmem).1⟩
  have hlog : ∑ p ∈ P, Real.log p ≤ Chebyshev.theta T := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (le_div_iff₀ hL).mpr
  calc
    (P.card : ℝ) * L = ∑ _ ∈ P, L := by simp
    _ ≤ ∑ p ∈ P, K * Real.log p :=
      sum_le_sum (fun p hp => (hS p (mem_filter.mp hp).1).2)
    _ = K * ∑ p ∈ P, Real.log p := (mul_sum ..).symm
    _ ≤ K * (Real.log 4 * T) :=
      mul_le_mul_of_nonneg_left (hlog.trans (Chebyshev.theta_le_log4_mul_x hT)) hK.le
    _ ≤ K * (2 * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog4 hT) hK.le
    _ = _ := by ring

end GoldbachBridge.RoughReflection
