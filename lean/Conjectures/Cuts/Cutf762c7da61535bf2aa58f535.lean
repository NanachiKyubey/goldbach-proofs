import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比值为二的小情形
-- child 1 en: small case with ratio two
-- child 2 zh: 比值不为二的其余情形
-- child 2 en: remaining cases with ratio different from two

theorem Conjectures.Cuts.Cutf762c7da61535bf2aa58f535
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → v = 2 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → v ≠ 2 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id : ℕ) : ℝ) + C) :
    (have rad : ℕ → ℕ := fun n => n.primeFactors.prod id
     ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
       0 < u → u < v → u.Coprime v →
       Real.log ((v ^ 2 : ℕ) : ℝ) ≤
         (1 + ε) * Real.log ((rad (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) : ℕ) : ℝ) + C) := by
  dsimp only
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop
  by_cases h : v = 2 * u
  · exact (hC₁ u v hu huv hcop h).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ u v hu huv hcop h).trans (by linarith [le_max_right C₁ C₂])
