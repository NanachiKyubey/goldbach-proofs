import Mathlib

-- child 1 zh: 偶数 k 时的二进带质量下界
-- child 1 en: dyadic band mass lower bound restricted to even k
-- child 2 zh: 奇数 k 时的二进带质量下界
-- child 2 en: dyadic band mass lower bound restricted to odd k
-- The two children partition the quantified index k, so the parent follows by
-- Nat.even_or_odd together with min and max of the two constants.

theorem Conjectures.Cuts.Cutf636b28afe1aae55a7369087
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (6 : ℕ) ≤ x5 → Even x5 → have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ)); x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9)))
    (h₂ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (6 : ℕ) ≤ x5 → Odd x5 → have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ)); x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9))) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (6 : ℕ) ≤ x5 → have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ)); x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9)) := by
  obtain ⟨c1, hc1, K1, hK1⟩ := h₁
  obtain ⟨c2, hc2, K2, hK2⟩ := h₂
  refine ⟨min c1 c2, lt_min hc1 hc2, max K1 K2, ?_⟩
  intro k hk hk6
  have hk1 : K1 ≤ k := le_trans (le_max_left K1 K2) hk
  have hk2 : K2 ≤ k := le_trans (le_max_right K1 K2) hk
  rcases Nat.even_or_odd k with hev | hod
  · refine le_trans ?_ (hK1 k hk1 hk6 hev)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (by positivity)) (by positivity)
  · refine le_trans ?_ (hK2 k hk2 hk6 hod)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (by positivity)) (by positivity)
