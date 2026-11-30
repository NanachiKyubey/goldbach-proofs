import Mathlib

-- Cut for L-no-three-in-line-cut-e5dc7399bb335144ff6ddaca (module Conjectures.Cuts.Cut1503ae68d18a1f8f213547c5).
-- child 1 zh: 无穷多个模 4 余 1 的素数：对每个下界 x1 都存在素数 x2 > x1 且 x2 ≡ 1 (mod 4)。
--             （这是抛物/四抛物线构造需要的边长算术前提，可由二次互反律推出。）
-- child 1 en: Infinitely many primes congruent to 1 mod 4: for every bound x1 there is a prime
--            x2 > x1 with x2 % 4 = 1. This is the arithmetic input the parabolic constructions need.
-- child 2 zh: 模 4 余 1 的素数边长上的全部构造：这类边长存在满足行、列超额与共线三元组预算的格点集。
-- child 2 en: The whole construction on side lengths that are primes congruent to 1 mod 4.
-- The parent only has to pick such a side length beyond x1 and apply the construction.

theorem Conjectures.Cuts.Cut1503ae68d18a1f8f213547c5
    (h₁ : ∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2 ∧ x2 % (4 : ℕ) = (1 : ℕ))
    (h₂ : ∀ (x2 : ℕ), Nat.Prime x2 → x2 % (4 : ℕ) = (1 : ℕ) → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ ((3 / 2 : ℝ) + (1 / 4 : ℝ)) * (↑x2 : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.1 = x4}.card - (2 : ℕ))) : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.2 = x4}.card - (2 : ℕ))) : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 ≠ x4.1.2.2 ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) :
    ∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ ((3 / 2 : ℝ) + (1 / 4 : ℝ)) * (↑x2 : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.1 = x4}.card - (2 : ℕ))) : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.2 = x4}.card - (2 : ℕ))) : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 ≠ x4.1.2.2 ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ) := by
  intro x1
  obtain ⟨x2, hx2, hp, hm⟩ := h₁ x1
  exact ⟨x2, hx2, h₂ x2 hp hm⟩
