import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Cuts.Taskc756d49d2a9aef25ad6c2483 :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => x1 x3 - if x3 ^ (3 : ℕ) ≤ x2 then x1 x3 else (0 : ℝ); ∀ (x3 : ℕ), (8 : ℕ) ≤ x3 → ∀ (x5 : ℕ), Odd x5 → ∑ x7 ∈ Finset.range (x3 + (1 : ℕ) - x5), x2 x3 x7 * x2 x3 (x7 + x5) = (0 : ℝ)) := by
  let primeLog : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  let highWeight : ℕ → ℕ → ℝ := fun n p =>
    primeLog p - (if p ^ 3 ≤ n then primeLog p else 0)
  change ∀ (n : ℕ), 8 ≤ n → ∀ (h : ℕ), Odd h →
    (∑ p ∈ Finset.range (n + 1 - h), highWeight n p * highWeight n (p + h)) = 0
  intro n hn h ho
  have even_zero (p : ℕ) (he : Even p) : highWeight n p = 0 := by
    by_cases hp : Nat.Prime p
    · rcases hp.eq_two_or_odd' with htwo | hpOdd
      · subst p
        change primeLog 2 - (if (2 : ℕ) ^ 3 ≤ n then primeLog 2 else 0) = 0
        have htwo : (2 : ℕ) ^ 3 ≤ n := by change 8 ≤ n; exact hn
        rw [if_pos htwo]
        exact sub_self _
      · exact False.elim ((Nat.not_odd_iff_even.mpr he) hpOdd)
    · have hw : primeLog p = 0 := by simp only [primeLog, if_neg hp]
      change primeLog p - (if p ^ 3 ≤ n then primeLog p else 0) = 0
      rw [hw]
      simp
  change (∑ p ∈ Finset.range (n + 1 - h), highWeight n p * highWeight n (p + h)) = 0
  apply Finset.sum_eq_zero
  intro p hp
  rcases Nat.even_or_odd p with hep | hop
  · rw [even_zero p hep, zero_mul]
  · rw [even_zero (p + h) (hop.add_odd ho), mul_zero]
