import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比值为十五的小情形
-- child 1 en: small case with ratio fifteen
-- child 2 zh: 比值不为十五的其余情形
-- child 2 en: remaining cases with ratio different from fifteen

theorem Conjectures.Cuts.Cutc39f85a790b1c00bcd2e2a36
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) → v = 15 * u →
      (u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) → v ≠ 15 * u →
      (u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id : ℕ) : ℝ) + C) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Even (v - u) →
      (u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * ((v - u) / 2) * ((v + u) / 2)).primeFactors.prod id : ℕ) : ℝ) + C) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop heven hquality
  by_cases h : v = 15 * u
  · exact (hC₁ u v hu huv hcop heven h hquality).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ u v hu huv hcop heven h hquality).trans (by linarith [le_max_right C₁ C₂])
