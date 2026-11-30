import Mathlib

-- child 1 zh: 固定指数二下较小加数等于一
-- child 1 en: smaller summand one at fixed exponent two
-- child 2 zh: 固定指数二下较小加数大于一
-- child 2 en: smaller summand above one at fixed exponent two

theorem Conjectures.Cuts.Cut82183b0cbfedb996954d8d52
    (h₁ : ∃ C : ℝ, ∀ b : ℕ, 0 < b →
      Real.log ((1 : ℝ) + b) ≤
        2 * Real.log (((1 * b * (1 + b)).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a ≠ 1 → a.Coprime b →
      Real.log ((a : ℝ) + b) ≤
        2 * Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) + C) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id
     let h := fun (a b : ℕ) => Real.log ((a : ℝ) + b)
     let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)))
     ∃ B C : ℝ, 1 < B ∧ ∀ a b : ℕ,
       0 < a → 0 < b → a.Coprime b → h a b ≤ B * r a b + C) := by
  dsimp only
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨2, max C₁ C₂, by norm_num, ?_⟩
  intro a b ha hb hab
  by_cases h : a = 1
  · subst a
    exact (hC₁ b hb).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ a b ha hb h hab).trans (by linarith [le_max_right C₁ C₂])
