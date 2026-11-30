import Mathlib

-- child 1 zh: 大尺度窗口中 10^10 < x3 ≤ 10^11 的部分。
-- child 1 en: the part 10^10 < x3 ≤ 10^11 of the large-scale window.
-- child 2 zh: 10^11 < x3 ≤ 10^12 的部分。
-- child 2 en: the part 10^11 < x3 ≤ 10^12.

theorem Conjectures.Cuts.Cut1db8f453fb140af58e19561b
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ¬ x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      x3 ≤ (10 : ℕ) ^ (11 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ¬ x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      ¬ x3 ≤ (10 : ℕ) ^ (11 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ¬x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hgt
  by_cases h : x3 ≤ (10 : ℕ) ^ (11 : ℕ)
  · exact h₁ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hgt h
  · exact h₂ x1 x2 x3 hqlo hqhi hlt hcop hnlo hnhi hgt h
