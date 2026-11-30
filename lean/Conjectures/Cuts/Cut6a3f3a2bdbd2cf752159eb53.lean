import Mathlib

-- child 1 zh: 数字集含有不小于 ceil(b/2) 的数字（即 2d ≥ b）时，上半区间的数字串族具有正确的归一化计数——干净情形。
-- child 1 en: When the digit set reaches ceil(b/2) (that is, 2d >= b), the upper half-range word family has the correct normalized count; this is the clean regime.
-- child 2 zh: 数字集不触及 ceil(b/2)（只可能发生在奇底数、且最大数字恰为 floor(b/2)）时的边界情形。
-- child 2 en: The boundary regime where no digit reaches ceil(b/2); this can only happen for odd bases with largest digit exactly floor(b/2).

theorem Conjectures.Cuts.Cut6a3f3a2bdbd2cf752159eb53
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → (∃ x4 ∈ x3, x1 ≤ 2 * x4) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → (¬∃ x4 ∈ x3, x1 ≤ 2 * x4) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  intro x1 hx1 x3 hx3 hc2 hc3 hupper
  by_cases h : ∃ x4 ∈ x3, x1 ≤ 2 * x4
  · exact h₁ x1 hx1 x3 hx3 hc2 hc3 hupper h
  · exact h₂ x1 hx1 x3 hx3 hc2 hc3 hupper h
