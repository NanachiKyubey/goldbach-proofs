import Mathlib

-- child 1 zh: 比值小分支：当 x4 不超过 x3 的平方时，冻结的上界成立。
-- child 1 en: Small-ratio branch: the frozen upper bound holds when x4 is at most the square of x3.
-- child 2 zh: 比值大分支：当 x3 的平方严格小于 x4 时，同一上界成立。
-- child 2 en: Large-ratio branch: the same upper bound holds when the square of x3 is strictly less than x4.

theorem Conjectures.Cuts.Cutde7da2271a1e41cc2d1b17ed
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ),
      (0 : ℕ) < x3 → x3 < x4 → x3 ≠ (1 : ℕ) → x3.Coprime x4 →
      x2 ≤ x3 + x4 →
      x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id < x3 + x4 →
      x4 ≤ x3 ^ (2 : ℕ) →
      ↑x3 + ↑x4 ≤ x1 * ↑(x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id) ^ (2 : ℕ))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ),
      (0 : ℕ) < x3 → x3 < x4 → x3 ≠ (1 : ℕ) → x3.Coprime x4 →
      x2 ≤ x3 + x4 →
      x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id < x3 + x4 →
      x3 ^ (2 : ℕ) < x4 →
      ↑x3 + ↑x4 ≤ x1 * ↑(x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id) ^ (2 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x3 ≠ (1 : ℕ) → x3.Coprime x4 → x2 ≤ x3 + x4 → x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id < x3 + x4 → ↑x3 + ↑x4 ≤ x1 * ↑(x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id) ^ (2 : ℕ)) := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := h₁
  obtain ⟨c₂, hc₂, N₂, hN₂⟩ := h₂
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, max N₁ N₂, ?_⟩
  intro x3 x4 hx3pos hx34 hx3ne hcop hsum hrad
  by_cases hsmall : x4 ≤ x3 ^ (2 : ℕ)
  · have hb := hN₁ x3 x4 hx3pos hx34 hx3ne hcop
      (le_trans (le_max_left N₁ N₂) hsum) hrad hsmall
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (by positivity))
  · have hlarge : x3 ^ (2 : ℕ) < x4 := Nat.lt_of_not_ge hsmall
    have hb := hN₂ x3 x4 hx3pos hx34 hx3ne hcop
      (le_trans (le_max_right N₁ N₂) hsum) hrad hlarge
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (by positivity))

