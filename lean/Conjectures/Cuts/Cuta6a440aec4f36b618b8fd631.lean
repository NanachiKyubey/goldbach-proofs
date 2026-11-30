import Mathlib

-- child 1 zh: 小 ε 段 (ε ≤ 1/2) 上，三次多项式例外指标计数界成立。
-- child 1 en: On the small-epsilon range (ε <= 1/2) the bad-index count bound holds.
-- child 2 zh: 大 ε 段 (1/2 < ε ≤ 1) 上，同一计数界成立。
-- child 2 en: On the large-epsilon range (1/2 < ε <= 1) the same bound holds.
theorem Conjectures.Cuts.Cuta6a440aec4f36b618b8fd631
    (h₁ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → x4 ≤ (1 / 2 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    (h₂ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ¬ x4 ≤ (1 / 2 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    : (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4))) := by
  intro x1 hdeg hlc x4 hx4 hx1
  by_cases hcut : x4 ≤ 1 / 2
  · exact h₁ x1 hdeg hlc x4 hx4 hx1 hcut
  · exact h₂ x1 hdeg hlc x4 hx4 hx1 hcut
