import Mathlib
import Conjectures.JoshiAbc.FreyHullTransfer

-- child 1 zh: 辅助素数等于七的情形
-- child 1 en: parameter case with auxiliary prime equal to seven
-- child 2 zh: 辅助素数不等于七的其余情形
-- child 2 en: remaining parameter cases with auxiliary prime different from seven

theorem Conjectures.Cuts.Cut7f4af0781dd42bf876cbc5ca
    (h₁ : ∀ l : ℕ, l.Prime → 7 ≤ l → l = 7 → ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b →
      Real.log (16 * ((a : ℝ) ^ 2 + a * b + b ^ 2)) / 2 ≤
        (1 + 4 * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))) *
          Real.log ((a * b * (a + b)).primeFactors.prod id : ℕ) + K)
    (h₂ : ∀ l : ℕ, l.Prime → 7 ≤ l → l ≠ 7 → ∃ K : ℝ, ∀ a b : ℕ,
      0 < a → 0 < b → a.Coprime b →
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
  by_cases h : l = 7
  · exact h₁ l hl hseven h
  · exact h₂ l hl hseven h
