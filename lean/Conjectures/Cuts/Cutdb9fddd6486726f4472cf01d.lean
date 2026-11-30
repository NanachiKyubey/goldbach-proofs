import Mathlib

-- child 1 zh: 倒数素数和的上界在 10^6 < x ≤ 10^9 的低段上成立。
-- child 1 en: The reciprocal-prime-sum upper bound holds on the low range 10^6 < x ≤ 10^9.
-- child 2 zh: 倒数素数和的上界在 10^9 ≤ x ≤ 10^12 的高段上成立。
-- child 2 en: The same upper bound holds on the high range 10^9 ≤ x ≤ 10^12.
theorem Conjectures.Cuts.Cutdb9fddd6486726f4472cf01d
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1))
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1)) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1) := by
  intro x1 h6 h12
  by_cases h : x1 ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact h1 x1 h6 h
  · exact h2 x1 (le_of_lt (lt_of_not_ge h)) h12
