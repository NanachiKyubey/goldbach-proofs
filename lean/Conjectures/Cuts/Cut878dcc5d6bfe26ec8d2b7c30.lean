import Mathlib

-- child 1 zh: 只对位数参数 x8 是 3 的倍数的情形证明同样的计数上界。
-- child 1 en: The same counting bound, restricted to digit counts x8 divisible by 3.
-- child 2 zh: 只对位数参数 x8 不是 3 的倍数的情形证明同样的计数上界。
-- child 2 en: The same counting bound, restricted to digit counts x8 not divisible by 3.

theorem Conjectures.Cuts.Cut878dcc5d6bfe26ec8d2b7c30
  (h₁ : by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → x8 % (3 : ℕ) = (0 : ℕ) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6))
  (h₂ : by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ¬ (x8 % (3 : ℕ) = (0 : ℕ)) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6)) :
  (by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6)) := by
  classical
  intro x1 hx1 x3 hsub hcard
  obtain ⟨x6₁, x7₁, h6₁, h6₂, h7₁, h₁'⟩ := h₁ x1 hx1 x3 hsub hcard
  obtain ⟨x6₂, x7₂, h6₃, h6₄, h7₂, h₂'⟩ := h₂ x1 hx1 x3 hsub hcard
  refine ⟨min x6₁ x6₂, max x7₁ x7₂, ?_, ?_, ?_, ?_⟩
  · exact lt_min h6₁ h6₃
  · exact lt_of_le_of_lt (min_le_left x6₁ x6₂) h6₂
  · exact lt_of_lt_of_le h7₁ (le_max_left x7₁ x7₂)
  · intro x8 x9 hmem
    have hcard : (0 : ℝ) ≤ ↑x9.card := by positivity
    have hb : (1 : ℝ) ≤ (1 : ℝ) + ↑x9.card := by linarith
    by_cases h : x8 % (3 : ℕ) = (0 : ℕ)
    · have hexp : (1 : ℝ) - x6₁ ≤ (1 : ℝ) - min x6₁ x6₂ := by linarith [min_le_left x6₁ x6₂]
      have hr : ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6₁) ≤ ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - min x6₁ x6₂) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      have hstep : x7₁ * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6₁) ≤ max x7₁ x7₂ * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - min x6₁ x6₂) :=
        le_trans (mul_le_mul_of_nonneg_left hr (le_of_lt h7₁)) (mul_le_mul_of_nonneg_right (le_max_left x7₁ x7₂) (by positivity))
      intro x11 h11a h11b
      exact le_trans (h₁' x8 x9 hmem h x11 h11a h11b) hstep
    · have hexp : (1 : ℝ) - x6₂ ≤ (1 : ℝ) - min x6₁ x6₂ := by linarith [min_le_right x6₁ x6₂]
      have hr : ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6₂) ≤ ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - min x6₁ x6₂) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      have hstep : x7₂ * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6₂) ≤ max x7₁ x7₂ * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - min x6₁ x6₂) :=
        le_trans (mul_le_mul_of_nonneg_left hr (le_of_lt h7₂)) (mul_le_mul_of_nonneg_right (le_max_right x7₁ x7₂) (by positivity))
      intro x11 h11a h11b
      exact le_trans (h₂' x8 x9 hmem h x11 h11a h11b) hstep
