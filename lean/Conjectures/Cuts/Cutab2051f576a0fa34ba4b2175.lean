import Mathlib

-- child 1 zh: 固定指数二下较小加数等于一
-- child 1 en: smaller summand one at fixed exponent two
-- child 2 zh: 固定指数二下较小加数大于一
-- child 2 en: smaller summand above one at fixed exponent two

theorem Conjectures.Cuts.Cutab2051f576a0fa34ba4b2175
    (h₁ : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ b : ℕ,
      1 < b → N ≤ 1 + b →
      (1).primeFactors.prod id * b.primeFactors.prod id * (1 + b).primeFactors.prod id < 1 + b →
      (1 : ℝ) + b ≤ K *
        (((1).primeFactors.prod id * b.primeFactors.prod id * (1 + b).primeFactors.prod id : ℕ) : ℝ) ^ 2)
    (h₂ : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ a b : ℕ,
      0 < a → a < b → a ≠ 1 → a.Coprime b → N ≤ a + b →
      a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id < a + b →
      (a : ℝ) + b ≤ K *
        ((a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id : ℕ) : ℝ) ^ 2) :
    (∃ B K : ℝ, 1 < B ∧ 0 < K ∧ ∃ N : ℕ, ∀ a b : ℕ,
      0 < a → a < b → a.Coprime b → N ≤ a + b →
      a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id < a + b →
      (a : ℝ) + b ≤ K *
        ((a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id : ℕ) : ℝ) ^ B) := by
  obtain ⟨K₁, hK₁, N₁, hN₁⟩ := h₁
  obtain ⟨K₂, hK₂, N₂, hN₂⟩ := h₂
  refine ⟨2, max K₁ K₂, by norm_num, ?_, max N₁ N₂, ?_⟩
  · exact lt_of_lt_of_le hK₁ (le_max_left K₁ K₂)
  · intro a b ha hab hcop hN hquality
    by_cases h : a = 1
    · subst a
      have hN₁' : N₁ ≤ 1 + b := (le_max_left N₁ N₂).trans hN
      have hh := hN₁ b hab hN₁' hquality
      rw [Real.rpow_two]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (sq_nonneg _))
    · have hN₂' : N₂ ≤ a + b := (le_max_right N₁ N₂).trans hN
      have hh := hN₂ a b ha hab h hcop hN₂' hquality
      rw [Real.rpow_two]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (sq_nonneg _))
