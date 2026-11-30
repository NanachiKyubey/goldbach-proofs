import Mathlib

-- child 1 zh: 小尺度窗口 8·10^9 ≤ x3 ≤ 9·10^9 的部分。
-- child 1 en: the small-scale part 8·10^9 ≤ x3 ≤ 9·10^9 of the window.
-- child 2 zh: 9·10^9 < x3 ≤ 10^10 的部分。
-- child 2 en: the part 9·10^9 < x3 ≤ 10^10.

theorem Conjectures.Cuts.Cut04c948a2d22f60c693e7b75b
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      x3 ≤ (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      ¬ x3 ≤ (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hwin
  by_cases h : x3 ≤ (9 : ℕ) * (10 : ℕ) ^ (9 : ℕ)
  · exact h₁ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hwin h
  · exact h₂ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hwin h
