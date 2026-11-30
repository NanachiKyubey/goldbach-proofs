import Mathlib
-- child 1 zh: 阈值以下同一估计
-- child 1 en: same estimate below the threshold
-- child 2 zh: 阈值以上同一估计
-- child 2 en: same estimate above the threshold
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut7af6039c35273fbfae0c1913 (h₁ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, x7 ≤ (1000000 : ℕ) → (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (1000000 : ℕ) < x7 → (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) := by
  dsimp only
  dsimp only at h₁ h₂
  obtain ⟨a₁, b₁, ha₁, hb₁lt, hb₁pos, k₁, hk₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, hb₂lt, hb₂pos, k₂, hk₂⟩ := h₂
  refine ⟨min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂, lt_of_le_of_lt (min_le_left a₁ a₂) hb₁lt, lt_of_lt_of_le hb₁pos (le_max_left b₁ b₂), max (max k₁ k₂) 1, ?_⟩
  intro x7 hx7
  have h1x : (1 : ℕ) ≤ x7 := le_trans (le_max_right (max k₁ k₂) 1) hx7
  have hx1 : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast h1x
  by_cases hle : x7 ≤ (1000000 : ℕ)
  · have hk := hk₁ x7 (le_trans (le_trans (le_max_left k₁ k₂) (le_max_left (max k₁ k₂) 1)) hx7) hle
    have hb : b₁ ≤ max b₁ b₂ := le_max_left b₁ b₂
    have hpow : (x7 : ℝ) ^ ((1 : ℝ) - a₁) ≤ (x7 : ℝ) ^ ((1 : ℝ) - min a₁ a₂) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left a₁ a₂])
    have hb0 : (0 : ℝ) ≤ max b₁ b₂ := le_trans (le_of_lt hb₁pos) (le_max_left b₁ b₂)
    have hp0 : (0 : ℝ) ≤ (x7 : ℝ) ^ ((1 : ℝ) - a₁) := Real.rpow_nonneg (by positivity) _
    exact le_trans hk (mul_le_mul hb hpow hp0 hb0)
  · have hk := hk₂ x7 (le_trans (le_trans (le_max_right k₁ k₂) (le_max_left (max k₁ k₂) 1)) hx7) (not_le.mp hle)
    have hb : b₂ ≤ max b₁ b₂ := le_max_right b₁ b₂
    have hpow : (x7 : ℝ) ^ ((1 : ℝ) - a₂) ≤ (x7 : ℝ) ^ ((1 : ℝ) - min a₁ a₂) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_right a₁ a₂])
    have hb0 : (0 : ℝ) ≤ max b₁ b₂ := le_trans (le_of_lt hb₁pos) (le_max_left b₁ b₂)
    have hp0 : (0 : ℝ) ≤ (x7 : ℝ) ^ ((1 : ℝ) - a₂) := Real.rpow_nonneg (by positivity) _
    exact le_trans hk (mul_le_mul hb hpow hp0 hb0)
