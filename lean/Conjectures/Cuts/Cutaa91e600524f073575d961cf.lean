import Mathlib

-- child 1 zh: 对任意 X，二进区间 (X, 2X] 上 (6k-1, 6k+1) 与 (6k+1, 6k+5) 的合并冯·曼戈尔特相关和等于 2X 与 X 处累积和之差。
-- child 1 en: For every X, the combined dyadic (X, 2X] von Mangoldt correlation along (6k-1, 6k+1) and (6k+1, 6k+5) equals the difference of cumulative sums at 2X and X.
-- child 2 zh: 存在正常数 A 使合并模 6 冯·曼戈尔特累积和满足 Hardy-Littlewood 渐近式 S₆(N) = A N + o(N)。
-- child 2 en: There exists a constant A > 0 such that the combined mod-6 von Mangoldt cumulative sum satisfies the Hardy-Littlewood asymptotic S₆(N) = A N + o(N).

theorem Conjectures.Cuts.Cutaa91e600524f073575d961cf
  (h₁ : ∀ (X : ℕ),
    (∑ k ∈ Finset.Ioc X (2 * X),
      ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) +
    (∑ k ∈ Finset.Ioc X (2 * X),
      ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) =
    (∑ k ∈ Finset.Icc 1 (2 * X),
      (ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1) +
       ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5))) -
    (∑ k ∈ Finset.Icc 1 X,
      (ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1) +
       ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5))))
  (h₂ : ∃ (A : ℝ), (0 : ℝ) < A ∧ ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
    |(∑ k ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1) +
       ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5))) -
      A * (N : ℝ)| ≤ ε * (N : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 ≤ x3 ∧ x1 * ↑x3 < ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ArithmeticFunction.vonMangoldt ((6 : ℕ) * x4 - (1 : ℕ)) * ArithmeticFunction.vonMangoldt ((6 : ℕ) * x4 + (1 : ℕ)) + ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ArithmeticFunction.vonMangoldt ((6 : ℕ) * x4 + (1 : ℕ)) * ArithmeticFunction.vonMangoldt ((6 : ℕ) * x4 + (5 : ℕ))) := by
  rcases h₂ with ⟨A, hA, hasymp⟩
  obtain ⟨N₀, hN₀⟩ := hasymp (A / 8) (by positivity)
  refine ⟨A / 2, by positivity, fun B => ?_⟩
  let X : ℕ := max B (max N₀ 1)
  refine ⟨X, le_max_left _ _, ?_⟩
  have hXN : N₀ ≤ X := (le_max_left N₀ 1).trans (le_max_right B _)
  have hX1 : 1 ≤ X := (le_max_right N₀ 1).trans (le_max_right B _)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hS2 := abs_le.mp (hN₀ (2 * X) (by omega))
  have hS1 := abs_le.mp (hN₀ X hXN)
  have hdiff := h₁ X
  rw [hdiff]
  push_cast at hS2
  nlinarith only [hA, hXpos, hS2.1, hS1.2]
