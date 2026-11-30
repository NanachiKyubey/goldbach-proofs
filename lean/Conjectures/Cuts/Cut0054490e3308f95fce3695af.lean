import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 比值为二的小情形
-- child 1 en: small case with ratio two
-- child 2 zh: 比值不为二的其余情形
-- child 2 en: remaining cases with ratio different from two

theorem Conjectures.Cuts.Cut0054490e3308f95fce3695af
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) → v = 2 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          (v - u).primeFactors.prod id * (v + u).primeFactors.prod id : ℕ) : ℝ) + C)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) → v ≠ 2 * u →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          (v - u).primeFactors.prod id * (v + u).primeFactors.prod id : ℕ) : ℝ) + C) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u v : ℕ,
      0 < u → u < v → u.Coprime v → Odd (v - u) →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤
        (1 + ε) * Real.log ((u.primeFactors.prod id * v.primeFactors.prod id *
          (v - u).primeFactors.prod id * (v + u).primeFactors.prod id : ℕ) : ℝ) + C) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop hodd
  by_cases h : v = 2 * u
  · exact (hC₁ u v hu huv hcop hodd h).trans (by linarith [le_max_left C₁ C₂])
  · exact (hC₂ u v hu huv hcop hodd h).trans (by linarith [le_max_right C₁ C₂])
