import Mathlib

/-! An elementary power bound for the number of divisors. -/

namespace Goldbach.SquareShift

open Finset

private lemma succ_cube_le_eight_mul_two_pow (a : ℕ) : (a + 1) ^ 3 ≤ 8 * 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : 3 ≤ a
    · have hlin : 4 * (a + 1 + 1) ≤ 5 * (a + 1) := by omega
      have hpow := Nat.pow_le_pow_left hlin 3
      norm_num only [mul_pow, Nat.reducePow] at hpow
      calc
        _ ≤ 2 * (a + 1) ^ 3 := by omega
        _ ≤ 2 * (8 * 2 ^ a) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ 2 a]; ac_rfl
    · interval_cases a <;> decide

private lemma succ_cube_le_pow {p : ℕ} (hp : 8 ≤ p) (a : ℕ) : (a + 1) ^ 3 ≤ p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      _ ≤ (2 * (a + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * (a + 1) ^ 3 := by norm_num only [mul_pow, Nat.reducePow]
      _ ≤ 8 * p ^ a := Nat.mul_le_mul_left _ ih
      _ ≤ p * p ^ a := Nat.mul_le_mul_right _ hp
      _ = _ := (pow_succ' p a).symm

/-- The cube of the number of divisors of a positive natural is at most `16 ^ 3` times it. -/
theorem card_divisors_cube_le {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ^ 3 ≤ 16 ^ 3 * m := by
  have hsmall : (m.primeFactors.filter (· < 8)).card ≤ 4 := by
    calc
      _ ≤ ({2, 3, 5, 7} : Finset ℕ).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hpm, hp8⟩ := mem_filter.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hpm
        have hp2 := hprime.two_le
        interval_cases p <;> norm_num at hprime <;> decide
      _ = 4 := by decide
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (if p < 8 then 8 else 1) * p ^ m.factorization p := by
      apply Finset.prod_le_prod'
      intro p hp
      split_ifs with hp8
      · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        exact (succ_cube_le_eight_mul_two_pow _).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
      · simpa using succ_cube_le_pow (by omega : 8 ≤ p) (m.factorization p)
    _ = 8 ^ (m.primeFactors.filter (· < 8)).card * m := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        ← Nat.prod_primeFactors_pow_factorization hm]
    _ ≤ 16 ^ 3 * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) hsmall)

end Goldbach.SquareShift
