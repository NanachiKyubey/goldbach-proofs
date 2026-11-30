import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比值为四十八的小情形
-- child 1 en: small case with ratio forty-eight
-- child 2 zh: 比值不为四十八的其余情形
-- child 2 en: remaining cases with ratio different from forty-eight

theorem Conjectures.Cuts.Cut7e2691cfe61d0520cd44cccd
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) → v = 48 * u →
      (u * v * (v - u) * (v + u)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * (v - u) * (v + u)).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) → v ≠ 48 * u →
      (u * v * (v - u) * (v + u)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * (v - u) * (v + u)).primeFactors.prod id : ℕ) : ℝ) + C) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) →
      (u * v * (v - u) * (v + u)).primeFactors.prod id < v ^ 2 →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log (((u * v * (v - u) * (v + u)).primeFactors.prod id : ℕ) : ℝ) + C) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop hodd hquality
  by_cases h : v = 48 * u
  · exact (hC₁ u v hu huv hcop hodd h hquality).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ u v hu huv hcop hodd h hquality).trans (by linarith [le_max_right C₁ C₂])
