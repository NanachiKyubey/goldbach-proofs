import Mathlib

-- Split by row count: bounded rows (x2 <= 2000) and unbounded rows (x2 > 2000).
-- The two branches need different combinatorial regimes; the constants are merged by max.
theorem Conjectures.Cuts.Cut23758e77dc0965b520d228cc
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → x2 ≤ 2000 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → 2000 < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1 := by
  obtain ⟨c1, hc1, H1⟩ := h₁
  obtain ⟨c2, hc2, H2⟩ := h₂
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left _ _), ?_⟩
  intro x2 x3 x4 hx2 hx2' hx3 hbool hrank
  by_cases hle : x2 ≤ 2000
  · obtain ⟨w1, w2, w12, h12, hmono, hsize, _⟩ := H1 x2 x3 x4 hx2 hx2' hle hx3 hbool hrank
    refine ⟨w1, w2, w12, h12, hmono, ?_, lt_of_lt_of_le hc1 (le_max_left _ _)⟩
    have hr : (0:ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hcm : c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
      apply mul_le_mul_of_nonneg_right (le_max_left _ _) hr
    have h2le : Real.rpow 2 (c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow 2 (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm
    calc (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow 2 (c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := hsize
      _ ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow 2 (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h2le
          positivity
  · push_neg at hle
    obtain ⟨w1, w2, w12, h12, hmono, hsize, _⟩ := H2 x2 x3 x4 hx2 hx2' hle hx3 hbool hrank
    refine ⟨w1, w2, w12, h12, hmono, ?_, lt_of_lt_of_le hc1 (le_max_left _ _)⟩
    have hr : (0:ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hcm : c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
      apply mul_le_mul_of_nonneg_right (le_max_right _ _) hr
    have h2le : Real.rpow 2 (c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow 2 (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm
    calc (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow 2 (c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := hsize
      _ ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow 2 (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h2le
          positivity
