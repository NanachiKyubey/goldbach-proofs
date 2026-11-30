import Mathlib

-- Cut for L-no-three-in-line-cut-f1691f82f65b7aafb6a76d53 (module Conjectures.Cuts.Cut77572f8ed8845c20989fc2c8).
-- child 1 zh: 任意大的素数：对每个下界 x1 都存在素数 x2 > x1（欧几里得定理的直接推论）。
-- child 1 en: Arbitrarily large primes: for every bound x1 there is a prime x2 with x1 < x2.
-- child 2 zh: 素数边长上的全部构造：对每个素数边长 x2，存在满足约束的格点集 x3，
--            使 2*x2 加上有序共线三元组数不超过 x3 的点数。
-- child 2 en: The whole construction on prime side lengths: for every prime x2 there is a grid
--            point set x3 inside [0,x2)^2 whose size dominates 2*x2 plus the ordered collinear
--            triple count.
-- The parent then only has to pick a prime side length beyond x1 and apply the construction.

theorem Conjectures.Cuts.Cut77572f8ed8845c20989fc2c8
    (h₁ : ∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2)
    (h₂ : ∀ (x2 : ℕ), Nat.Prime x2 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ (2 : ℝ) * (↑x2 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) :
    ∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ (2 : ℝ) * (↑x2 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ) := by
  intro x1
  obtain ⟨x2, hx2, hp⟩ := h₁ x1
  exact ⟨x2, hx2, h₂ x2 hp⟩
