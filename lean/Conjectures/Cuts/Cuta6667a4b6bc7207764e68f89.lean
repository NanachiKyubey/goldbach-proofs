import Mathlib

-- child 1 zh: 同一平方亏量窗口界，但窗口右端点 n 限制为偶数。
-- child 1 en: The squared-shortfall window bound restricted to even window endpoints.
-- child 2 zh: 同一平方亏量窗口界，但窗口右端点 n 限制为奇数。
-- child 2 en: The same bound restricted to odd window endpoints.
-- child 3 zh: 廉价的实指对数比较：exp 100 小于 x 蕴含 100 小于 log x。
-- child 3 en: A cheap real exponential-versus-logarithm comparison.

theorem Conjectures.Cuts.Cuta6667a4b6bc7207764e68f89
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) =>   have x2 : ℕ := {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (4 : ℕ) * x2 ∧ (4 : ℕ) * x2 ≤ (3 : ℕ) * x1 ∧ Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;   have x3 : ℝ := ∏ x3 ∈ x1.primeFactors with (2 : ℕ) < x3, ((↑x3 : ℝ) - (1 : ℝ)) / ((↑x3 : ℝ) - (2 : ℝ));   (↑x2 : ℝ) * Real.log (↑x1 : ℝ) ^ (2 : ℕ) / ((↑x1 : ℝ) * x3); have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.Icc (x2 - x3) x2 | (4 : ℕ) ≤ x4 ∧ Even x4}; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (∑ x5 ∈ x2 x3 x4, x1 x5) / (↑(x2 x3 x4).card : ℝ); ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → x10 ^ (2 : ℕ) ≤ x9 → Even x9 → (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x6 ≤ (↑x10 : ℝ) → ∑ x15 ∈ x2 x9 x10, Max.max (0 : ℝ) (x3 x9 x10 / (2 : ℝ) - x1 x15) ^ (2 : ℕ) ≤ x7 * (↑x10 : ℝ) / Real.log (↑x9 : ℝ) ^ x4)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) =>   have x2 : ℕ := {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (4 : ℕ) * x2 ∧ (4 : ℕ) * x2 ≤ (3 : ℕ) * x1 ∧ Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;   have x3 : ℝ := ∏ x3 ∈ x1.primeFactors with (2 : ℕ) < x3, ((↑x3 : ℝ) - (1 : ℝ)) / ((↑x3 : ℝ) - (2 : ℝ));   (↑x2 : ℝ) * Real.log (↑x1 : ℝ) ^ (2 : ℕ) / ((↑x1 : ℝ) * x3); have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.Icc (x2 - x3) x2 | (4 : ℕ) ≤ x4 ∧ Even x4}; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (∑ x5 ∈ x2 x3 x4, x1 x5) / (↑(x2 x3 x4).card : ℝ); ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → x10 ^ (2 : ℕ) ≤ x9 → Odd x9 → (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x6 ≤ (↑x10 : ℝ) → ∑ x15 ∈ x2 x9 x10, Max.max (0 : ℝ) (x3 x9 x10 / (2 : ℝ) - x1 x15) ^ (2 : ℕ) ≤ x7 * (↑x10 : ℝ) / Real.log (↑x9 : ℝ) ^ x4)
    (h₃ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) =>   have x2 : ℕ := {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (4 : ℕ) * x2 ∧ (4 : ℕ) * x2 ≤ (3 : ℕ) * x1 ∧ Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;   have x3 : ℝ := ∏ x3 ∈ x1.primeFactors with (2 : ℕ) < x3, ((↑x3 : ℝ) - (1 : ℝ)) / ((↑x3 : ℝ) - (2 : ℝ));   (↑x2 : ℝ) * Real.log (↑x1 : ℝ) ^ (2 : ℕ) / ((↑x1 : ℝ) * x3); have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.Icc (x2 - x3) x2 | (4 : ℕ) ≤ x4 ∧ Even x4}; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (∑ x5 ∈ x2 x3 x4, x1 x5) / (↑(x2 x3 x4).card : ℝ); ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → x10 ^ (2 : ℕ) ≤ x9 → (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x6 ≤ (↑x10 : ℝ) → ∑ x15 ∈ x2 x9 x10, Max.max (0 : ℝ) (x3 x9 x10 / (2 : ℝ) - x1 x15) ^ (2 : ℕ) ≤ x7 * (↑x10 : ℝ) / Real.log (↑x9 : ℝ) ^ x4) := by
  dsimp only at h₁ h₂ ⊢
  intro x4 hx4
  obtain ⟨x6a, x7a, h6a, h7a, x8a, ha⟩ := h₁ x4 hx4
  obtain ⟨x6b, x7b, h6b, h7b, x8b, hb⟩ := h₂ x4 hx4
  refine ⟨max x6a x6b, x7a + x7b, lt_of_lt_of_le h6a (le_max_left _ _), by linarith, max (max x8a x8b) 3, ?_⟩
  intro x9 x10 hx8 hx10 hx10sq hcond
  have hx8a : x8a ≤ x9 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx8
  have hx8b : x8b ≤ x9 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx8
  have hx9 : 3 ≤ x9 := le_trans (le_max_right _ _) hx8
  have hx9pos : (0 : ℝ) < (↑x9 : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < x9)
  have hlog : (1 : ℝ) ≤ Real.log (↑x9 : ℝ) := by
    rw [Real.le_log_iff_exp_le hx9pos]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hx9)
  have hbase : (0 : ℝ) ≤ (↑x9 : ℝ) ^ (7 / 120 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x9) _
  have hcond_a : (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x6a ≤ (↑x10 : ℝ) := by
    have hmono : Real.log (↑x9 : ℝ) ^ x6a ≤ Real.log (↑x9 : ℝ) ^ (max x6a x6b) :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    exact le_trans (mul_le_mul_of_nonneg_left hmono hbase) hcond
  have hcond_b : (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x6b ≤ (↑x10 : ℝ) := by
    have hmono : Real.log (↑x9 : ℝ) ^ x6b ≤ Real.log (↑x9 : ℝ) ^ (max x6a x6b) :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
    exact le_trans (mul_le_mul_of_nonneg_left hmono hbase) hcond
  have hL : (0 : ℝ) < Real.log (↑x9 : ℝ) ^ x4 :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlog) x4
  by_cases he : Even x9
  · have ha' := ha x9 x10 hx8a hx10 hx10sq he hcond_a
    refine le_trans ha' ?_
    gcongr
    have hnn : (0 : ℝ) ≤ (↑x10 : ℝ) := Nat.cast_nonneg x10
    nlinarith [h7b, hnn]
  · have ho : Odd x9 := Nat.not_even_iff_odd.mp he
    have hb' := hb x9 x10 hx8b hx10 hx10sq ho hcond_b
    refine le_trans hb' ?_
    gcongr
    have hnn : (0 : ℝ) ≤ (↑x10 : ℝ) := Nat.cast_nonneg x10
    nlinarith [h7a, hnn]
