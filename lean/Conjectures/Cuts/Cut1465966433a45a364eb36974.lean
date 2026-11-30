import Mathlib

-- child 1 zh: 较小加数等于一的情形
-- child 1 en: case where the smaller summand is one
-- child 2 zh: 较小加数大于一的其余情形
-- child 2 en: remaining cases where the smaller summand exceeds one

theorem Conjectures.Cuts.Cut1465966433a45a364eb36974
    (h₁ : ∃ C : ℝ, ∀ b : ℕ, 0 < b →
      (∃ t : ℕ, t ^ 2 ∣ 1 + b ∧ (1 + b) ^ 7 < t ^ 30) →
      (∃ u : ℕ, u ^ 2 ∣ Max.max 1 b ∧ Max.max 1 b ^ 7 < u ^ 30) →
      Real.log ((1 : ℝ) + b) ≤
        (15 / 8 : ℝ) * Real.log (((1 * b * (1 + b)).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a ≠ 1 → a.Coprime b →
      (∃ t : ℕ, t ^ 2 ∣ a + b ∧ (a + b) ^ 7 < t ^ 30) →
      (∃ u : ℕ, u ^ 2 ∣ Max.max a b ∧ Max.max a b ^ 7 < u ^ 30) →
      Real.log ((a : ℝ) + b) ≤
        (15 / 8 : ℝ) * Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) + C) :
    (∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (∃ t : ℕ, t ^ 2 ∣ a + b ∧ (a + b) ^ 7 < t ^ 30) →
      (∃ u : ℕ, u ^ 2 ∣ Max.max a b ∧ Max.max a b ^ 7 < u ^ 30) →
      Real.log ((a + b : ℕ) : ℝ) ≤
        (15 / 8 : ℝ) * Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) + C) := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨max C₁ C₂, ?_⟩
  intro a b ha hb hab hs hmax
  by_cases h : a = 1
  · subst a
    have hh := hC₁ b hb hs hmax
    have hh' : Real.log ((1 + b : ℕ) : ℝ) ≤
        (15 / 8 : ℝ) * Real.log (((1 * b * (1 + b)).primeFactors.prod id : ℕ) : ℝ) + C₁ := by
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    exact hh'.trans (by linarith [le_max_left C₁ C₂])
  · have hh := hC₂ a b ha hb h hab hs hmax
    have hh' : Real.log ((a + b : ℕ) : ℝ) ≤
        (15 / 8 : ℝ) * Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) + C₂ := by
      simpa only [Nat.cast_add] using hh
    exact hh'.trans (by linarith [le_max_right C₁ C₂])
