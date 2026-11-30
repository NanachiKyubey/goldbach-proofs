import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对任意 X ≥ 50，严格短窗 (X, 51X/50) 上的冯·曼戈尔特孪生相关和等于两个前缀和之差。
-- child 1 en: For every X ≥ 50, the strict short-window (X, 51X/50) von Mangoldt twin correlation equals the difference of two cumulative sums.
-- child 2 zh: 存在常数 A > 0 使孪生冯·曼戈尔特前缀和 ψ₂(N) 满足渐近式 ψ₂(N) = A N + o(N)。
-- child 2 en: There exists a constant A > 0 such that the twin von Mangoldt cumulative sum ψ₂(N) satisfies the Hardy-Littlewood asymptotic ψ₂(N) = A N + o(N).

theorem Conjectures.Cuts.Cut66d94d37cba615793f211d9c
    (h₁ : ∀ (X : ℕ), (50 : ℕ) ≤ X →
      (∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) =
      (∑ n ∈ Finset.range ((51 * X - 1) / 50 + 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) -
      (∑ n ∈ Finset.range (X + 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)))
    (h₂ : ∃ (A : ℝ), (0 : ℝ) < A ∧ ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      |(∑ n ∈ Finset.range (N + 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) - A * (N : ℝ)| ≤
        ε * (N : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) with x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3, ArithmeticFunction.vonMangoldt x5 * ArithmeticFunction.vonMangoldt (x5 + (2 : ℕ))) := by
  rcases h₂ with ⟨A, hA, hasymp⟩
  obtain ⟨N₀, hN₀⟩ := hasymp (A / 500) (by positivity)
  refine ⟨A / 200, by positivity, max N₀ 200, fun X hX => ?_⟩
  have hXN : N₀ ≤ X := (le_max_left N₀ 200).trans hX
  have hX200 : 200 ≤ X := (le_max_right N₀ 200).trans hX
  let M : ℕ := (51 * X - 1) / 50
  have hM_ge_X : X ≤ M := by dsimp [M]; omega
  have hM_lo_nat : 51 * X - 50 ≤ 50 * M := by dsimp [M]; omega
  have hM_hi_nat : 50 * M ≤ 51 * X := by dsimp [M]; omega
  have hX_R : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX200
  have hM_lo : 51 * (X : ℝ) - 50 ≤ 50 * (M : ℝ) := by
    have hNat : 51 * X ≤ 50 * M + 50 := by omega
    have hReal : (51 : ℝ) * (X : ℝ) ≤ 50 * (M : ℝ) + 50 := by exact_mod_cast hNat
    linarith only [hReal]
  have hM_hi : 50 * (M : ℝ) ≤ 51 * (X : ℝ) := by exact_mod_cast hM_hi_nat
  have hS_M := abs_le.mp (hN₀ M (le_trans hXN hM_ge_X))
  have hS_X := abs_le.mp (hN₀ X hXN)
  have hdiff := h₁ X (by omega)
  rw [hdiff]
  have hlin : (X : ℝ) / 200 ≤ (499 / 500 : ℝ) * (M : ℝ) -
      (501 / 500 : ℝ) * (X : ℝ) := by
    linarith only [hX_R, hM_lo]
  have hscaled := mul_le_mul_of_nonneg_left hlin hA.le
  dsimp only [M] at hscaled hS_M
  nlinarith only [hscaled, hS_M.1, hS_X.2]
