import Mathlib

-- child 1 zh: 父题在 3 <= x1 <= 16 一段模数上的断言。
-- child 1 en: The parent claim restricted to moduli 3 <= x1 <= 16.
-- child 2 zh: 父题在 17 <= x1 <= 30 一段模数上的断言。
-- child 2 en: The parent claim restricted to moduli 17 <= x1 <= 30.

theorem Conjectures.Cuts.Cut13e5d49fee64c45ed22f2b33
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (16 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient) ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (17 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient) ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient) ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h30 hlt hcop hbig
  by_cases h : x1 ≤ (16 : ℕ)
  · exact hA x1 x2 x3 h3 h hlt hcop hbig
  · exact hB x1 x2 x3 (by omega) h30 hlt hcop hbig
