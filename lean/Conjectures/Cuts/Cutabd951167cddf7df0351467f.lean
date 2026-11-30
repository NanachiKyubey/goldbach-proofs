import Mathlib

-- child 1 zh: 秩不超过 1000 的分支：存在统一常数，使布尔矩阵有大的单色子矩形。
-- child 1 en: Low-rank branch: there is a uniform constant giving a large monochromatic subrectangle.
-- child 2 zh: 秩大于 1000 的分支：存在统一常数，使布尔矩阵有大的单色子矩形。
-- child 2 en: High-rank branch: there is a uniform constant giving a large monochromatic subrectangle.

theorem Conjectures.Cuts.Cutabd951167cddf7df0351467f
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ≤ (1000 : ℕ) → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) < x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  intro x2 x3 x4 hx2 hx2' hx3 hb hr
  by_cases hle : x4.rank ≤ (1000 : ℕ)
  · obtain ⟨A, B, v, hmono, hbound⟩ := H₁ x2 x3 x4 hx2 hx2' hx3 hb hr hle
    refine ⟨A, B, v, hmono, ?_⟩
    have hrp : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
    have hcexp : c₁ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hrp
    have hrle : Real.rpow (2 : ℝ) (c₁ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrle (by positivity))
  · have hgt : (1000 : ℕ) < x4.rank := Nat.lt_of_not_ge hle
    obtain ⟨A, B, v, hmono, hbound⟩ := H₂ x2 x3 x4 hx2 hx2' hx3 hb hr hgt
    refine ⟨A, B, v, hmono, ?_⟩
    have hrp : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
    have hcexp : c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hrp
    have hrle : Real.rpow (2 : ℝ) (c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrle (by positivity))
