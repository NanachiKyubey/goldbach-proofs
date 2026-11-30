import Mathlib
open scoped BigOperators

/-!
# 拆题：L-goldbach-cut-623eb52cdf1bd37a88d7d4b7 按指数阈值两分

父题断言：对每个次数至少 3 的整系数多项式与每个正指数 x3，存在常数 x5 给出三元组等和碰撞计数界。
本拆法按指数大小分成两支：x3 ≤ 1 与 1 < x3。两支各自只覆盖一半的指数范围，都严格弱于父题，
合起来即父题。常数 x5 的量词位于 x3 之后、x6 之前，所以按 x3 切分时两支可直接分别取用，无需合并常数。
该维度与已有的两种拆法（按多项式次数、按区间长度）正交。
-/

-- child 1 zh: 指数不超过 1 时，三元组等和碰撞计数不超过 C·M^ε·|A|^(4 或 3)。
-- child 1 en: the collision bound for exponents at most 1
-- child 2 zh: 指数大于 1 时，三元组等和碰撞计数不超过 C·M^ε·|A|^(4 或 3)。
-- child 2 en: the collision bound for exponents greater than 1

theorem Conjectures.Cuts.Cutefdfcd4b2fc56b8a30dfaf45
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (3 : ℕ))), x12.2 ≠ x12.1 ∘ ⇑x13}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → (1 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (3 : ℕ))), x12.2 ≠ x12.1 ∘ ⇑x13}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (3 : ℕ))), x12.2 ≠ x12.1 ∘ ⇑x13}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ) := by
  intro P hdeg ε hε
  by_cases h : ε ≤ 1
  · exact h₁ P hdeg ε hε h
  · exact h₂ P hdeg ε hε (lt_of_not_ge h)
