import Mathlib

-- child 1 zh: 参数不超过一百时，窗口内奇素数的计数下界成立。
-- child 1 en: Up to one hundred the lower bound for the odd prime count in the window holds.
-- child 2 zh: 参数超过一百时同一下界成立。
-- child 2 en: Beyond one hundred the same lower bound holds.

theorem Conjectures.Cuts.Cut7e4ec83eba39e0c33f766e03
    (h0 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 → (x2 ≤ 100) →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * x4) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         x1 * x4 ≤ ↑x5.card ^ (2 : ℕ))
    (h2 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 → (100 < x2) →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * x4) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         x1 * x4 ≤ ↑x5.card ^ (2 : ℕ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * x4) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         x1 * x4 ≤ ↑x5.card ^ (2 : ℕ)) := by
  obtain ⟨c0, hc0, h0'⟩ := h0
  obtain ⟨c2, hc2, h2'⟩ := h2
  have hc : (0:ℝ) < min c0 c2 := lt_min hc0 hc2
  refine ⟨min c0 c2, hc, ?_⟩
  intro x2 h2le
  by_cases h : x2 ≤ 100
  · have b := h0' x2 h2le h
    have hle : min c0 c2 ≤ c0 := min_le_left _ _
    dsimp only at b ⊢
    have hmul : min c0 c2 * Real.log x2 ^ (2:ℕ) ≤ c0 * Real.log x2 ^ (2:ℕ) := by
      apply mul_le_mul_of_nonneg_right hle
      positivity
    linarith [b, hmul]
  · have b := h2' x2 h2le (lt_of_not_ge h)
    have hle : min c0 c2 ≤ c2 := min_le_right _ _
    dsimp only at b ⊢
    have hmul : min c0 c2 * Real.log x2 ^ (2:ℕ) ≤ c2 * Real.log x2 ^ (2:ℕ) := by
      apply mul_le_mul_of_nonneg_right hle
      positivity
    linarith [b, hmul]
