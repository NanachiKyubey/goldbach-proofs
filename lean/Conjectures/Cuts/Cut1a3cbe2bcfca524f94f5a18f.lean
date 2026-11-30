import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比值为三的小情形
-- child 1 en: small case with ratio three
-- child 2 zh: 比值不为三的其余情形
-- child 2 en: remaining cases with ratio different from three

theorem Conjectures.Cuts.Cut1a3cbe2bcfca524f94f5a18f
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) → v = 3 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          ((v - u) / 2).primeFactors.prod id * ((v + u) / 2).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) → v ≠ 3 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          ((v - u) / 2).primeFactors.prod id * ((v + u) / 2).primeFactors.prod id : ℕ) : ℝ) + C) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          ((v - u) / 2).primeFactors.prod id * ((v + u) / 2).primeFactors.prod id : ℕ) : ℝ) + C) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop heven
  by_cases h : v = 3 * u
  · exact (hC₁ u v hu huv hcop heven h).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ u v hu huv hcop heven h).trans (by linarith [le_max_right C₁ C₂])
