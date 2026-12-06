import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Real.Basic

/-! Uniform bounds on the divisor function and its ordered-factorization variants. -/

namespace Goldbach

open Finset

private theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

private theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

/-- Each fixed power of the number of divisors is bounded by a constant times the input. -/
theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

/-- The number of ordered `j`-fold factorizations is at most `d(m)^(j-1)` for `j ≥ 1`. -/
theorem zeta_pow_apply_le_card_divisors_pow (j m : ℕ) (hj : 1 ≤ j) :
    (ArithmeticFunction.zeta ^ j) m ≤ m.divisors.card ^ (j - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  clear hj
  simp only [Nat.add_sub_cancel]
  induction r generalizing m with
  | zero => by_cases hm : m = 0 <;> simp [hm]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ r := by
        refine sum_le_sum fun d hd ↦ (ih d).trans ?_
        obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
        exact Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hm hdm)) r
      _ = _ := by simp [pow_succ']

end Goldbach
