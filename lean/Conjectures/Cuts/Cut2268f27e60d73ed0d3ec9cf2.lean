import Mathlib

-- child 1 zh: 核心区间 0 < eps <= 3/8 的三次平衡例外界（真正的困难部分）。
-- child 1 en: The cubic balanced exceptional bound on the core range 0 < eps <= 3/8.
-- child 2 zh: 区间 3/8 <= eps <= 1 的同一界；此处可用基数 <= N 与 N <= N^(5/8+eps) 的平凡估计。
-- child 2 en: The same bound on 3/8 <= eps <= 1; on this range it follows from card <= N and N <= N^(5/8+eps).

theorem Conjectures.Cuts.Cut2268f27e60d73ed0d3ec9cf2
    (h1 : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4))
    (h2 : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           (3 / 8 : ℝ) ≤ x4 → x4 ≤ (1 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (1 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  intro P hdeg hlead ε hε hε1
  by_cases hsmall : ε ≤ 3 / 8
  · exact h1 P hdeg hlead ε hε hsmall
  · exact h2 P hdeg hlead ε hε (by linarith) hε1
