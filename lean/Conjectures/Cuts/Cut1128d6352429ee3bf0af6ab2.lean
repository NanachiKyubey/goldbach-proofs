import Mathlib

-- child 1 zh: 偶模数下在 8·10⁹ ≤ x3 ≤ 9·10⁹ 的低段上，误差不超过 4√x3 + log x3。
-- child 1 en: For even moduli on the low range 8000000000 <= x3 <= 9*10^9 the error is at most 4 sqrt(x3) + log(x3).
-- child 2 zh: 偶模数下在 9·10⁹ ≤ x3 ≤ 10¹⁰ 的高段上，误差不超过 4√x3 + log x3。
-- child 2 en: For even moduli on the high range 9*10^9 <= x3 <= 10^10 the same error bound holds.
theorem Conjectures.Cuts.Cut1128d6352429ee3bf0af6ab2
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → x3 ≤ (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6 hp7
  by_cases hcut : x3 ≤ (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ)
  · exact h1 x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hcut
  · exact h2 x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hp6 hp7 (le_of_lt (lt_of_not_ge hcut))
