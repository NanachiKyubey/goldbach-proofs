import Mathlib

-- child 1 zh: 小 ε 段 (ε ≤ 3/16) 上，三次多项式例外指标计数界成立。
-- child 1 en: On the small-epsilon range (ε <= 3/16) the bad-index count bound holds.
-- child 2 zh: 大 ε 段 (3/16 < ε ≤ 3/8) 上，同一计数界成立。
-- child 2 en: On the large-epsilon range (1/2 < ε <= 1) the same bound holds.
theorem Conjectures.Cuts.Cut0eef72948c58534f60b37561
    (h₁ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (3 / 8 : ℝ) → x4 ≤ (3 / 16 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    (h₂ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (3 / 8 : ℝ) → ¬ x4 ≤ (3 / 16 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    : (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (3 / 8 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → (have x10 : ℕ → Prop := fun (x10 : ℕ) => (have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1; ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ)); (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4))) := by
  intro x1 hdeg hlc x4 hx4 hx1
  by_cases hcut : x4 ≤ 3 / 16
  · exact h₁ x1 hdeg hlc x4 hx4 hx1 hcut
  · exact h₂ x1 hdeg hlc x4 hx4 hx1 hcut

