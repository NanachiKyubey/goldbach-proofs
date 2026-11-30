import Mathlib

-- child 1 zh: 小参数段 0 小于 eps 且 eps 不超过 1 上的三元差值计数界。
-- child 2 zh: 大参数段 1 不超过 eps 上的同一计数界。

theorem Conjectures.Cuts.Cuta42b6a84f5fe292e71ffbc72
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (ℕ × ℕ) := {x10 ∈ x8 ×ˢ x8 | x10.1 ≠ x10.2};                   have x11 : ℕ × ℕ → ℤ := fun (x11 : ℕ × ℕ) => Polynomial.eval (↑x11.1) x1 - Polynomial.eval (↑x11.2) x1;                   have x12 : Finset ℤ := Finset.image x11 x10;                   have x13 : Finset (Fin (3 : ℕ) → ℤ) := {x13 ∈ Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x12 | ∑ x14 : Fin (3 : ℕ), x13 x14 = (0 : ℤ)};                   ↑x13.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → (1 : ℝ) ≤ x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (ℕ × ℕ) := {x10 ∈ x8 ×ˢ x8 | x10.1 ≠ x10.2};                   have x11 : ℕ × ℕ → ℤ := fun (x11 : ℕ × ℕ) => Polynomial.eval (↑x11.1) x1 - Polynomial.eval (↑x11.2) x1;                   have x12 : Finset ℤ := Finset.image x11 x10;                   have x13 : Finset (Fin (3 : ℕ) → ℤ) := {x13 ∈ Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x12 | ∑ x14 : Fin (3 : ℕ), x13 x14 = (0 : ℤ)};                   ↑x13.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (ℕ × ℕ) := {x10 ∈ x8 ×ˢ x8 | x10.1 ≠ x10.2};                   have x11 : ℕ × ℕ → ℤ := fun (x11 : ℕ × ℕ) => Polynomial.eval (↑x11.1) x1 - Polynomial.eval (↑x11.2) x1;                   have x12 : Finset ℤ := Finset.image x11 x10;                   have x13 : Finset (Fin (3 : ℕ) → ℤ) := {x13 ∈ Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x12 | ∑ x14 : Fin (3 : ℕ), x13 x14 = (0 : ℤ)};                   ↑x13.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro x1 hdeg x3 hx3
  by_cases h : x3 ≤ 1
  · exact h₁ x1 hdeg x3 hx3 h
  · exact h₂ x1 hdeg x3 hx3 (le_of_lt (lt_of_not_ge h))
