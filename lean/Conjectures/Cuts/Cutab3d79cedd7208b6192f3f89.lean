import Mathlib

-- child 1 zh: 行数偶数的布尔矩阵：存在正常数，使所有满足冻结假设的偶数行矩阵都有常数矩形覆盖。
-- child 1 en: Boolean matrices with an even number of rows: a positive constant works for all
-- even-row matrices satisfying the frozen hypotheses.
-- child 2 zh: 行数奇数的布尔矩阵：存在正常数，使所有满足冻结假设的奇数行矩阵都有常数矩形覆盖。
-- child 2 en: Boolean matrices with an odd number of rows: a positive constant works for all
-- odd-row matrices satisfying the frozen hypotheses.

theorem Conjectures.Cuts.Cutab3d79cedd7208b6192f3f89
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → Even x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℕ) ≤ x2)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → ¬ Even x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℕ) ≤ x2) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℕ) ≤ x2) := by
  classical
  obtain ⟨a1, ha1, h1⟩ := h₁
  obtain ⟨a2, ha2, h2⟩ := h₂
  refine ⟨max a1 a2, lt_of_lt_of_le ha1 (le_max_left a1 a2), ?_⟩
  intro x2 x3 x4 hx2 hx2big hx3 h01 hr hrk
  let r : ℝ := (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  by_cases he : Even x2
  · obtain ⟨R, C, v, hrect, hbound, hx2nonneg⟩ := h1 x2 x3 x4 hx2 hx2big he hx3 h01 hr hrk
    refine ⟨R, C, v, hrect, ?_, hx2nonneg⟩
    have hexp : a1 * r ≤ max a1 a2 * r := mul_le_mul_of_nonneg_right (le_max_left a1 a2) hr0
    have hrp : Real.rpow (2 : ℝ) (a1 * r) ≤ Real.rpow (2 : ℝ) (max a1 a2 * r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    dsimp only [r] at hrp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
  · obtain ⟨R, C, v, hrect, hbound, hx2nonneg⟩ := h2 x2 x3 x4 hx2 hx2big he hx3 h01 hr hrk
    refine ⟨R, C, v, hrect, ?_, hx2nonneg⟩
    have hexp : a2 * r ≤ max a1 a2 * r := mul_le_mul_of_nonneg_right (le_max_right a1 a2) hr0
    have hrp : Real.rpow (2 : ℝ) (a2 * r) ≤ Real.rpow (2 : ℝ) (max a1 a2 * r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    dsimp only [r] at hrp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
