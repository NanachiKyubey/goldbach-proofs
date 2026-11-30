import Mathlib

-- child 1 zh: 在 x1 不超过 (10 : ℝ) ^ 27 的段上，结论在同一批前提下成立。
-- child 1 en: On the segment x1 at most (10 : ℝ) ^ 27 the claim holds under the same hypotheses.
-- child 2 zh: 在 x1 超过 (10 : ℝ) ^ 27 的尾段上，结论在同一批前提下成立。
-- child 2 en: On the tail where x1 exceeds (10 : ℝ) ^ 27 the claim holds under the same hypotheses.

theorem Conjectures.Cuts.Cut3ee67a6378382916f5e0b853
    (h₁ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ 27 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1))
    (h₂ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ 27 < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 ha hb
  by_cases hcut : x1 ≤ (10 : ℝ) ^ 27
  · exact h₁ x1 ha hb hcut
  · exact h₂ x1 ha hb (lt_of_not_ge hcut)
