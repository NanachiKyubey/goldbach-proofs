import Mathlib
-- child 1 en: the bound holds on the window x6 <= 1000000
-- child 1 zh: 在 x6 <= 1000000 的窗口上该界成立
-- child 2 en: the bound holds on the window 1000000 < x6
-- child 2 zh: 在 1000000 < x6 的窗口上该界成立
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut51cdd220110745cf535f5dbc (h₁ : have x1 : ℕ → Bool := fun (x1 : ℕ) => Decidable.decide (Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)); let x2 : ℕ → Prop := fun (x2 : ℕ) => (1 : ℕ) ≤ x2 ∧ ¬(Nat.Prime ((6 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ))) ∧ {x3 ∈ Finset.range ((x2 ^ (3 : ℕ) - (1 : ℕ)) / (2 : ℕ) + (1 : ℕ)) | x1 x3 = Bool.true ∧ x1 (x2 ^ (3 : ℕ) - (1 : ℕ) - x3) = Bool.true}.card = (0 : ℕ); ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 ≤ (1000000 : ℕ) → ↑(Finset.filter x2 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3)) (h₂ : have x1 : ℕ → Bool := fun (x1 : ℕ) => Decidable.decide (Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)); let x2 : ℕ → Prop := fun (x2 : ℕ) => (1 : ℕ) ≤ x2 ∧ ¬(Nat.Prime ((6 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ))) ∧ {x3 ∈ Finset.range ((x2 ^ (3 : ℕ) - (1 : ℕ)) / (2 : ℕ) + (1 : ℕ)) | x1 x3 = Bool.true ∧ x1 (x2 ^ (3 : ℕ) - (1 : ℕ) - x3) = Bool.true}.card = (0 : ℕ); ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (1000000 : ℕ) < x6 → ↑(Finset.filter x2 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3)) :
    (have x1 : ℕ → Bool := fun (x1 : ℕ) => Decidable.decide (Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)); let x2 : ℕ → Prop := fun (x2 : ℕ) => (1 : ℕ) ≤ x2 ∧ ¬(Nat.Prime ((6 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ))) ∧ {x3 ∈ Finset.range ((x2 ^ (3 : ℕ) - (1 : ℕ)) / (2 : ℕ) + (1 : ℕ)) | x1 x3 = Bool.true ∧ x1 (x2 ^ (3 : ℕ) - (1 : ℕ) - x3) = Bool.true}.card = (0 : ℕ); ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ↑(Finset.filter x2 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3)) := by
  dsimp only
  dsimp only at h₁ h₂
  rcases h₁ with ⟨a₁, b₁, ha₁, hlt₁, hb₁, k₁, hk₁⟩
  rcases h₂ with ⟨a₂, b₂, ha₂, hlt₂, hb₂, k₂, hk₂⟩
  refine ⟨min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂, lt_of_le_of_lt (min_le_left a₁ a₂) hlt₁, lt_of_lt_of_le hb₁ (le_max_left b₁ b₂), max (max k₁ k₂) 1, ?_⟩
  intro x6 hx6
  have hx6' : (1 : ℝ) ≤ (x6 : ℝ) := by
    have h1 : 1 ≤ x6 := le_trans (le_max_right (max k₁ k₂) 1) hx6
    exact_mod_cast h1
  by_cases hle : x6 ≤ 1000000
  · have hk : k₁ ≤ x6 := le_trans (le_trans (le_max_left k₁ k₂) (le_max_left (max k₁ k₂) 1)) hx6
    have h := hk₁ x6 hk hle
    refine le_trans h ?_
    exact mul_le_mul (le_max_left b₁ b₂) (Real.rpow_le_rpow_of_exponent_le hx6' (by linarith [min_le_left a₁ a₂])) (by positivity) (le_trans (le_of_lt hb₁) (le_max_left b₁ b₂))
  · have hk : k₂ ≤ x6 := le_trans (le_trans (le_max_right k₁ k₂) (le_max_left (max k₁ k₂) 1)) hx6
    have h := hk₂ x6 hk (not_le.mp hle)
    refine le_trans h ?_
    exact mul_le_mul (le_max_right b₁ b₂) (Real.rpow_le_rpow_of_exponent_le hx6' (by linarith [min_le_right a₁ a₂])) (by positivity) (le_trans (le_of_lt hb₂) (le_max_right b₁ b₂))
