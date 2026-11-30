import Mathlib

-- child 1 zh: 尾段下半 10^12 到 10^15 的窗口例外上界。
-- child 2 zh: 尾段上半 10^15 以上的同一上界。

theorem Conjectures.Cuts.Cutc694236e6f2a3af550c78766
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → x8 ≤ (10 : ℝ) ^ (15 : ℕ) → ↑{x14 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → (10 : ℝ) ^ (15 : ℕ) ≤ x8 → ↑{x14 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x14 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro x1 hx1 x3 x4 h3 h4
  obtain ⟨n1, h1'⟩ := h₁ x1 hx1 x3 x4 h3 h4
  obtain ⟨n2, h2'⟩ := h₂ x1 hx1 x3 x4 h3 h4
  refine ⟨max n1 n2, ?_⟩
  intro x8 x9 hx8 hlo hx9 hbig
  by_cases h : x8 ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1' x8 x9 (le_trans (le_max_left _ _) hx8) hlo hx9 hbig h
  · have hge : (10 : ℝ) ^ (15 : ℕ) ≤ x8 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h2' x8 x9 (le_trans (le_max_right _ _) hx8) hlo hx9 hbig hge
