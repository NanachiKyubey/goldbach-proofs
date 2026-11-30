import Mathlib

open Finset

/- child 1 zh: 短窗段：小于 2N 的偶数目标上，低中心表示数的例外计数上界成立。
   child 1 en: Short range: the exceptional count of low central representation counts is bounded on even targets below 2N.
   child 2 zh: 长尾段：不小于 2N 的偶数目标上，同样的例外计数上界成立。
   child 2 en: Long tail: the same exceptional count bound holds on even targets at least 2N.
   Source: the target range bisection follows the short window and long tail split used by the counting route in goldbach-proofs. -/

theorem Conjectures.Cuts.Cutc423b2c0c40968eb05d079a2
    (hA : ∀ (x1 : ℕ → ℕ), ∀ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x5 < 2 * x4 → Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ))
    (hB : ∀ (x1 : ℕ → ℕ), ∀ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∀ (x4 : ℕ), ∀ (x5 : ℕ), 2 * x4 ≤ x5 → Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) := by
  intro x1
  obtain ⟨N, hN⟩ := hA x1 1 1 (by norm_num) (by norm_num)
  have hB3 : ∀ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∀ (x5 : ℕ), (2 : ℕ) * N ≤ x5 → Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ) := by
    intro x2 x3 hx2 hx3 x5 hx5 hev
    exact hB x1 x2 x3 hx2 hx3 N x5 hx5 hev
  refine ⟨1, 1, ⟨by norm_num, by norm_num, ⟨N, ?_⟩⟩⟩
  intro x5 hx5 hev
  by_cases hcase : x5 < 2 * N
  · exact hN x5 hx5 hcase hev
  · have hge : (2 : ℕ) * N ≤ x5 := by omega
    exact hB3 1 1 (by norm_num) (by norm_num) x5 hge hev
