import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 参数等于二的情形
-- child 1 en: parameter case with epsilon equal to two
-- child 2 zh: 参数不等于二的其余情形
-- child 2 en: remaining parameter cases with epsilon different from two

theorem Conjectures.Cuts.Cut605eef40942406567760d6c0
    (h₁ : ∃ C : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b →
      Real.log ((a : ℝ) + b) ≤
        3 * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ε ≠ 2 → ∃ C : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b →
      Real.log ((a : ℝ) + b) ≤
        (1 + ε) * Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + C) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id
     let h := fun (a b : ℕ) => Real.log ((a : ℝ) + b)
     let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)))
     ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ,
       0 < a → 0 < b → a.Coprime b → h a b ≤ (1 + ε) * r a b + C) := by
  dsimp only
  intro ε hε
  by_cases h : ε = 2
  · subst ε
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using h₁
  · exact h₂ ε hε h
