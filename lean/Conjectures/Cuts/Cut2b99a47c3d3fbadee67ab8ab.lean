import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对任意 ε > 0 及充分大的 N，区间 [0, N] 内非双素数对的冯·曼戈尔特高次幂污染和不超过 ε N。
-- child 1 en: For every ε > 0 and sufficiently large N, the non-prime-pair von Mangoldt contamination over [0, N] is at most ε N.
-- child 2 zh: 存在常数 A > 0 使仅对双素数对求和的冯·曼戈尔特累积和满足渐近式 A N + o(N)。
-- child 2 en: There exists a constant A > 0 such that the cumulative von Mangoldt sum restricted to twin-prime pairs satisfies the asymptotic A N + o(N).

theorem Conjectures.Cuts.Cut2b99a47c3d3fbadee67ab8ab
    (h₁ : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      (∑ n ∈ Finset.range (N + 1) with ¬(Nat.Prime n ∧ Nat.Prime (n + 2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) ≤ ε * (N : ℝ))
    (h₂ : ∃ (A : ℝ), (0 : ℝ) < A ∧ ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      |(∑ n ∈ Finset.range (N + 1) with Nat.Prime n ∧ Nat.Prime (n + 2),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) - A * (N : ℝ)| ≤
        ε * (N : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → |∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x7 * ArithmeticFunction.vonMangoldt (x7 + (2 : ℕ)) - x1 * ↑x5| ≤ x2 * ↑x5) := by
  rcases h₂ with ⟨A, hA, hprime⟩
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨N₁, herr⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hmain⟩ := hprime (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
    (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))
    (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2))
  have hnonneg : (0 : ℝ) ≤
      ∑ n ∈ Finset.range (N + 1) with ¬(Nat.Prime n ∧ Nat.Prime (n + 2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) :=
    Finset.sum_nonneg (fun n _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  have h1 := herr N ((le_max_left N₁ N₂).trans hN)
  have h2 := abs_le.mp (hmain N ((le_max_right N₁ N₂).trans hN))
  have hεN : (0 : ℝ) ≤ ε * (N : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg N)
  exact abs_le.mpr ⟨by linarith only [hsplit, hnonneg, h2.1, hεN],
    by linarith only [hsplit, h1, h2.2]⟩
