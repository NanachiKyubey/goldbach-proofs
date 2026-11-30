import Mathlib

-- child 1 zh: 冻结的 4/7 例外集上界，附加 0 ≤ x5 的冗余条件。
-- child 1 en: Frozen four-sevenths exception bound, plus redundant 0 ≤ x5.
-- child 2 zh: 同一上界，附加 0 ≤ x4 的冗余条件。
-- child 2 en: Same bound, plus redundant 0 ≤ x4.

theorem Conjectures.Cuts.Cut927c64d543364f483e606038
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) ∧ 0 ≤ x5)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) ∧ 0 ≤ x4) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1)) := by
  intro ε hε
  obtain ⟨C, N, hC, h⟩ := h₁ ε hε
  refine ⟨C, N, hC, ?_⟩
  intro n hn
  exact (h n hn).1
