import Mathlib

-- child 1 zh: 在 8·10⁹ ≤ x3 ≤ 5·10¹¹ 的下半段上，误差不超过 4√x3 + log x3。
-- child 1 en: On the lower half 8000000000 <= x3 <= 5*10^11 the error is at most 4 sqrt(x3) + log(x3).
-- child 2 zh: 在 5·10¹¹ ≤ x3 ≤ 10¹² 的上半段上，误差不超过 4√x3 + log x3。
-- child 2 en: On the upper half 5*10^11 <= x3 <= 10^12 the same error bound holds.
theorem Conjectures.Cuts.Cut972d76b6d30d5ef888aa193b
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (5 : ℕ) * (10 : ℕ) ^ (11 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (5 : ℕ) * (10 : ℕ) ^ (11 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6
  by_cases hcut : x3 ≤ (5 : ℕ) * (10 : ℕ) ^ (11 : ℕ)
  · exact h1 x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6 hcut
  · exact h2 x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6 (le_of_lt (lt_of_not_ge hcut))
