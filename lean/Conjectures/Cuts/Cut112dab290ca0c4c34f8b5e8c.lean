import Mathlib
import Conjectures.JoshiAbc.FreyHullTransfer

-- child 1 zh: 两个加数相等的对角线情形
-- child 1 en: diagonal case where the two summands are equal
-- child 2 zh: 两个加数不相等的非对角线情形
-- child 2 en: off-diagonal case where the two summands are distinct

theorem Conjectures.Cuts.Cut112dab290ca0c4c34f8b5e8c
    (h₁ : ∀ (l : ℕ), l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a = b →
      Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
        (1 + 4 * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))) *
          Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + K)
    (h₂ : ∀ (l : ℕ), l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a ≠ b →
      Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
        (1 + 4 * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))) *
          Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + K) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id
     let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)))
     ∀ l : ℕ, l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ,
       0 < a → 0 < b → a.Coprime b →
       Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
         (1 + 4 * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))) * r a b + K) := by
  dsimp only
  intro l hl hseven
  obtain ⟨K₁, hK₁⟩ := h₁ l hl hseven
  obtain ⟨K₂, hK₂⟩ := h₂ l hl hseven
  refine ⟨max K₁ K₂, ?_⟩
  intro a b ha hb hab
  by_cases h : a = b
  · subst b
    exact (hK₁ a a ha ha hab rfl).trans (by linarith [le_max_left K₁ K₂])
  · exact (hK₂ a b ha hb hab h).trans (by linarith [le_max_right K₁ K₂])
