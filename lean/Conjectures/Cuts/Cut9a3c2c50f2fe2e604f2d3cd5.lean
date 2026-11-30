import Mathlib

-- child 1 zh: 两个加数相等的对角线情形
-- child 1 en: diagonal case where the two summands are equal
-- child 2 zh: 两个加数不相等的非对角线情形
-- child 2 en: off-diagonal case where the two summands are distinct

theorem Conjectures.Cuts.Cut9a3c2c50f2fe2e604f2d3cd5
    (h₁ : ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a = b →
      Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
        (15 / 8 : ℝ) * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + K)
    (h₂ : ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a ≠ b →
      Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
        (15 / 8 : ℝ) * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + K) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id
     let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)))
     ∃ K : ℝ, ∀ a b : ℕ,
       0 < a → 0 < b → a.Coprime b →
       Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
         (15 / 8 : ℝ) * r a b + K) := by
  dsimp only
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨max K₁ K₂, ?_⟩
  intro a b ha hb hab
  by_cases h : a = b
  · subst b
    exact (hK₁ a a ha ha hab rfl).trans (by linarith [le_max_left K₁ K₂])
  · exact (hK₂ a b ha hb hab h).trans (by linarith [le_max_right K₁ K₂])
