import Mathlib
import Conjectures.Goldbach.CentralPositiveDensity

/-!
# A positive proportion of even numbers have a balanced Goldbach representation

The verified milestone `Conjectures.Goldbach.CentralPositiveDensity` states that a
positive proportion of the even numbers in `[x, 2x]` carry a central prime logarithmic
convolution of size at least `a x`.  A positive central convolution forces one summand
`p` with `n ≤ 3p ≤ 2n` and `n − p` prime, and then `n − p` also lies in `[n/3, 2n/3]`.
Hence a positive proportion of even numbers are sums of two primes both of which lie
in the central third.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace BalancedGoldbach

open Finset Classical

/-- There are `b > 0` and `X` such that for every `x ≥ X` at least `b x` even numbers
`n ∈ [x, 2x]` are sums `n = p + q` of two primes with `n ≤ 3p ≤ 2n` and
`n ≤ 3q ≤ 2n`. -/
theorem balanced_goldbach_positive_proportion :
    ∃ b : ℝ, 0 < b ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      b * (x : ℝ) ≤ (((Finset.Icc x (2 * x)).filter (fun n => Even n ∧
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) := by
  obtain ⟨a, b, ha, hb, X, hX⟩ := CentralPositiveDensity
  refine ⟨b, hb, X, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hxpos : (0 : ℝ) < (x : ℝ) := by
      have : 0 < x := Nat.pos_of_ne_zero hx0
      positivity
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let C : ℕ → ℝ := fun n => ∑ p ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n),
      w p * w (n - p)
    have hw : ∀ k : ℕ, 0 ≤ w k := by
      intro k
      dsimp [w]
      split_ifs with h
      · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
      · exact le_rfl
    have hC : ∀ n : ℕ, C n = ∑ p ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n),
        (if p.Prime then Real.log (p : ℝ) else 0) *
          (if (n - p).Prime then Real.log ((n - p : ℕ) : ℝ) else 0) := fun _ => rfl
    have hX' : b * (x : ℝ) ≤ ((((Finset.Icc x (2 * x)).filter Even).filter
        (fun n => a * (x : ℝ) ≤ C n)).card : ℝ) := hX x hx
    have hsub : ((Finset.Icc x (2 * x)).filter Even).filter (fun n => a * (x : ℝ) ≤ C n) ⊆
        (Finset.Icc x (2 * x)).filter (fun n => Even n ∧
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hn1, hCn⟩
      rw [Finset.mem_filter] at hn1
      rcases hn1 with ⟨hnI, heven⟩
      rw [Finset.mem_filter]
      refine ⟨hnI, heven, ?_⟩
      have hCpos : 0 < C n := lt_of_lt_of_le (mul_pos ha hxpos) hCn
      have hterm : ∀ p ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n),
          0 ≤ w p * w (n - p) := fun p _ => mul_nonneg (hw p) (hw (n - p))
      rw [hC n] at hCpos
      obtain ⟨p, hp, hpos⟩ := (Finset.sum_pos_iff_of_nonneg hterm).mp hCpos
      have hp' := Finset.mem_filter.mp hp
      have hprime : p.Prime := by
        by_contra hnp
        dsimp [w] at hpos
        simp [hnp] at hpos
      have hqprime : (n - p).Prime := by
        by_contra hnq
        dsimp [w] at hpos
        simp [hnq] at hpos
      refine ⟨p, n - p, hprime, hqprime, hp'.2.1, hp'.2.2, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
    have hcard := Finset.card_le_card hsub
    have hcast : ((((Finset.Icc x (2 * x)).filter Even).filter
        (fun n => a * (x : ℝ) ≤ C n)).card : ℝ) ≤
        (((Finset.Icc x (2 * x)).filter (fun n => Even n ∧
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) := by exact_mod_cast hcard
    linarith

end BalancedGoldbach
end Conjectures.Goldbach
