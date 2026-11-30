import Mathlib

-- child 1 zh: 在 0 < ε ≤ 1 上证明三目标素数卷积的单侧模型比较。
-- child 1 en: Prove the one-sided model comparison for tolerances up to one.
-- child 2 zh: 若单侧模型比较在 ε = 1 成立且目标数非负，则它对每个 ε ≥ 1 成立。
-- child 2 en: Extend the comparison from tolerance one to every larger tolerance for a nonnegative target.

theorem Conjectures.Cuts.Cut91f05a918f98292a579483f8
    (hSmall : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ p ∈ Finset.range (N + 1) with 3 * p ≤ 2 * N ∧ 2 * N ≤ 6 * p,
        ∑ j ∈ Finset.range 3, (if Nat.Prime p then Real.log p else 0) *
          if (N + 2 * j - 2 - p).Coprime 30 then (15 / 4 : ℝ) else 0) ≤
        (2 * ∑ p ∈ Finset.range (N + 1) with 3 * p ≤ 2 * N ∧ 2 * N ≤ 6 * p,
          ∑ j ∈ Finset.range 3, (if Nat.Prime p then Real.log p else 0) *
            if Nat.Prime (N + 2 * j - 2 - p) then Real.log ↑(N + 2 * j - 2 - p) else 0) +
          ε * N)
    (hGrow : ∀ M R n ε : ℝ, M ≤ 2 * R + 1 * n → 0 ≤ n → 1 ≤ ε →
      M ≤ 2 * R + ε * n) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if Nat.Prime (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) then Real.log ↑(x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) else (0 : ℝ)) + x1 * ↑x4) := by
  intro ε hε
  by_cases hle : ε ≤ 1
  · exact hSmall ε hε hle
  · obtain ⟨N₀, h⟩ := hSmall 1 zero_lt_one le_rfl
    refine ⟨N₀, fun N hN hEven => ?_⟩
    exact hGrow _ _ (N : ℝ) ε (h N hN hEven) (Nat.cast_nonneg N) (le_of_not_ge hle)
