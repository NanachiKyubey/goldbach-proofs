import Mathlib

-- child 1 zh: 偶数上界时，坏偶数的子集计数满足平方根界。
-- child 1 en: For even upper bounds the counting of bad even integers in a subset obeys the square-root bound.
-- child 2 zh: 奇数上界时同一边界成立。
-- child 2 en: For odd upper bounds the same square-root bound holds.

theorem Conjectures.Cuts.Cut84f978dd878e1fb04e80770d
    (h0 : have x1 : ℕ → Prop := fun (x1 : ℕ) => Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → (Even x4) → ∀ x6 ⊆ Finset.Icc (1 : ℕ) x4, (∀ x8 ∈ x6, x1 x8) → ↑x6.card ≤ x2 * √(↑x4 + (1 : ℝ)))
    (h2 : have x1 : ℕ → Prop := fun (x1 : ℕ) => Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → (Odd x4) → ∀ x6 ⊆ Finset.Icc (1 : ℕ) x4, (∀ x8 ∈ x6, x1 x8) → ↑x6.card ≤ x2 * √(↑x4 + (1 : ℝ))) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∀ x6 ⊆ Finset.Icc (1 : ℕ) x4, (∀ x8 ∈ x6, x1 x8) → ↑x6.card ≤ x2 * √(↑x4 + (1 : ℝ))) := by
  intro bad
  obtain ⟨c0, hc0, N0, h0'⟩ := h0
  obtain ⟨c2, hc2, N2, h2'⟩ := h2
  have hc : (0:ℝ) < max c0 c2 := by
    rcases le_total c0 c2 with h | h
    · rw [max_eq_right h]; exact hc2
    · rw [max_eq_left h]; exact hc0
  refine ⟨max c0 c2, hc, max N0 N2, ?_⟩
  intro x4 hx x6 hsub hall
  have hx0 : N0 ≤ x4 := le_trans (le_max_left _ _) hx
  have hx2 : N2 ≤ x4 := le_trans (le_max_right _ _) hx
  have hpos : (0:ℝ) ≤ √((x4:ℝ) + 1) := Real.sqrt_nonneg _
  rcases Nat.even_or_odd x4 with hev | hodd
  · have b := h0' x4 hx0 hev x6 hsub hall
    have hle : c0 ≤ max c0 c2 := le_max_left _ _
    nlinarith [b, mul_le_mul_of_nonneg_right hle hpos]
  · have b := h2' x4 hx2 hodd x6 hsub hall
    have hle : c2 ≤ max c0 c2 := le_max_right _ _
    nlinarith [b, mul_le_mul_of_nonneg_right hle hpos]
