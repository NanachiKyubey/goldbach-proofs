import Mathlib

-- child 1 zh: 同样的下界，只要求 1000000 以内且 x3 至少为 3 的有限区段。
-- child 1 en: The same lower bound restricted to the finite range x3 <= 1000000 with x3 >= 3.
-- child 2 zh: 同样的下界，只要求 x3 大于 1000000 的区段。
-- child 2 en: The same lower bound restricted to x3 > 1000000.

theorem Conjectures.Cuts.Cut6cec8049d3931a9d19bfa96b
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ max x2 3, x3 ≤ (1000000 : ℕ) → ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ max x2 3, (1000000 : ℕ) < x3 → ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card) := by
  obtain ⟨a₁, ha₁, b₁, hb₁⟩ := h₁
  obtain ⟨a₂, ha₂, b₂, hb₂⟩ := h₂
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max (max b₁ b₂) 3, ?_⟩
  intro x3 hx3 x5 hx5 x7 hx7
  have h3 : 3 ≤ x3 := le_trans (le_max_right _ _) hx3
  have hb1 : max b₁ 3 ≤ x3 :=
    max_le (le_trans (le_trans (le_max_left b₁ b₂) (le_max_left _ _)) hx3) h3
  have hb2 : max b₂ 3 ≤ x3 :=
    max_le (le_trans (le_trans (le_max_right b₁ b₂) (le_max_left _ _)) hx3) h3
  have hL : 0 < (Real.log (x3 : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) < (x3 : ℝ) := by exact_mod_cast (show 1 < x3 by omega)
    exact pow_pos (Real.log_pos h1) 2
  by_cases hle : x3 ≤ (1000000 : ℕ)
  · have hb := hb₁ x3 hb1 hle x5 hx5 x7 hx7
    rw [div_le_iff₀ hL] at hb ⊢
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) (Nat.cast_nonneg x3)) hb
  · have hb := hb₂ x3 hb2 (not_le.mp hle) x5 hx5 x7 hx7
    rw [div_le_iff₀ hL] at hb ⊢
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) (Nat.cast_nonneg x3)) hb
