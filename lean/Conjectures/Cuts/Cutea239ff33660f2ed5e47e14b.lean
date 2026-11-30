import Mathlib

-- child 1 zh: 数字集只有两个元素时，禁邻数字族的哥猜例外仍具幂节省：该分支 |S_k| ≤ 2，可直接取 δ = 1/2、C = 2。
-- child 1 en: With a two-element digit set the forbidden-neighbour family has at most two members at each length, so its Goldbach exceptions are power-sparse with exponent 1/2 and constant 2.
-- child 2 zh: 数字集至少三个元素时，禁邻数字族上半部分的双陈表示例外具幂节省（保留解析核）。
-- child 2 en: With at least three digits, two-Chen exceptions on the upper half of the forbidden-neighbour family stay power-sparse; this is the analytic core.

theorem Conjectures.Cuts.Cutea239ff33660f2ed5e47e14b
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → x3.card = (2 : ℕ) → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card →(3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) := by
  intro x1 hx1 x3 hx3 hcard
  by_cases hc : x3.card = 2
  · exact h₁ x1 hx1 x3 hx3 hcard hc
  · exact h₂ x1 hx1 x3 hx3 hcard (by omega)
