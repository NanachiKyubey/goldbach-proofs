import Mathlib

-- child 1 zh: 冻结的短窗例外集上界，附加 0 ≤ x7 的冗余条件。
-- child 1 en: Frozen short-window exception bound, plus redundant 0 ≤ x7.
-- child 2 zh: 同一上界，附加 0 ≤ x6 的冗余条件。
-- child 2 en: Same bound, plus redundant 0 ≤ x6.

theorem Conjectures.Cuts.Cute18bf78ddcbfb2c5693dbb9a
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 ∧ 0 ≤ x7)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 ∧ 0 ≤ x6) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro ε hε A
  obtain ⟨C, hC, N, h⟩ := h₁ ε hε A
  refine ⟨C, hC, N, ?_⟩
  intro x6 x7 hx5 hx76 hpow
  exact (h x6 x7 hx5 hx76 hpow).1
