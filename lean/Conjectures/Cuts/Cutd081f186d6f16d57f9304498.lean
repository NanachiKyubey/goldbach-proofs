import Mathlib

-- child 1 zh: 有限段中 x3 ≤ 10^10 的小尺度部分。
-- child 1 en: the small-scale half x3 ≤ 10^10 of the finite segment.
-- child 2 zh: 有限段中 10^10 < x3 ≤ 10^12 的大尺度部分。
-- child 2 en: the large-scale half 10^10 < x3 ≤ 10^12 of the finite segment.

theorem Conjectures.Cuts.Cutd081f186d6f16d57f9304498
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ¬ x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi
  by_cases h : x3 ≤ (10 : ℕ) ^ (10 : ℕ)
  · exact h₁ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi h
  · exact h₂ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi h
