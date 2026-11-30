import Mathlib

-- child 1 zh: 在 x1 不超过 (10 : ℝ) ^ 25 的段上，结论在同一批前提下成立。
-- child 1 en: On the segment x1 at most (10 : ℝ) ^ 25 the claim holds under the same hypotheses.
-- child 2 zh: 在 x1 超过 (10 : ℝ) ^ 25 的尾段上，结论在同一批前提下成立。
-- child 2 en: On the tail where x1 exceeds (10 : ℝ) ^ 25 the claim holds under the same hypotheses.

theorem Conjectures.Cuts.Cutd766edbcb9ffccf83928a215
    (h₁ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ 25 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1))
    (h₂ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ 25 < x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1)) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) := by
  intro x1 ha hb hc
  by_cases hcut : x1 ≤ (10 : ℝ) ^ 25
  · exact h₁ x1 ha hb hc hcut
  · exact h₂ x1 ha hb hc (lt_of_not_ge hcut)
