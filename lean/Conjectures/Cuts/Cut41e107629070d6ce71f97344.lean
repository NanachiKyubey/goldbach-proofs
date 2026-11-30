import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 两个加数相等的对角线情形
-- child 1 en: diagonal case where the two summands are equal
-- child 2 zh: 两个加数不相等的非对角线情形
-- child 2 en: off-diagonal case where the two summands are distinct

theorem Conjectures.Cuts.Cut41e107629070d6ce71f97344
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a = b →
      Real.log ((a : ℝ) + b) ≤
        (1 + ε) * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b → a ≠ b →
      Real.log ((a : ℝ) + b) ≤
        (1 + ε) * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + C) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id
     let h := fun (a b : ℕ) => Real.log ((a : ℝ) + b)
     let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)))
     ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ,
       0 < a → 0 < b → a.Coprime b → h a b ≤ (1 + ε) * r a b + C) := by
  dsimp only
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro a b ha hb hab
  by_cases h : a = b
  · subst b
    exact (hC₁ a a ha ha hab rfl).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ a b ha hb hab h).trans (by linarith [le_max_right C₁ C₂])
