import Mathlib

-- child 1 zh: 有界秩情形：存在正常数 x1，使每个秩不超过 1000000 的 0-1 矩阵都存在满足面积下界的单色矩形。
-- child 1 en: Bounded-rank case: there is a positive constant x1 such that every Boolean matrix with rank at most 1000000 has a monochromatic rectangle meeting the area bound.
-- child 2 zh: 大秩情形：存在正常数 x1，使每个秩大于 1000000 的 0-1 矩阵都存在满足面积下界的单色矩形。
-- child 2 en: Large-rank case: there is a positive constant x1 such that every Boolean matrix with rank above 1000000 has a monochromatic rectangle meeting the area bound.

theorem Conjectures.Cuts.Cut1dfed87ab03f0520cd69daa9
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → x4.rank ≤ (1000000 : ℕ) →
      ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ),
        (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) *
          Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧
        (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → (1000000 : ℕ) < x4.rank →
      ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ),
        (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) *
          Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧
        (0 : ℝ) < x1) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank →
      ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ),
        (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) *
          Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧
        (0 : ℝ) < x1) := by
  classical
  obtain ⟨a, ha, hA⟩ := h₁
  obtain ⟨b, hb, hB⟩ := h₂
  refine ⟨max a b, lt_of_lt_of_le ha (le_max_left a b), ?_⟩
  intro x2 x3 x4 hx2 hx2' hx3 hbool hr1 hr1000
  have hpow_nonneg : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  by_cases hle : x4.rank ≤ (1000000 : ℕ)
  · obtain ⟨x11, x12, x13, hrect, hbound, _⟩ := hA x2 x3 x4 hx2 hx2' hx3 hbool hr1 hr1000 hle
    refine ⟨x11, x12, x13, hrect, ?_, lt_of_lt_of_le ha (le_max_left a b)⟩
    have hexp : a * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max a b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left a b) hpow_nonneg
    have hrp : Real.rpow (2 : ℝ) (a * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max a b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
  · have hgt : (1000000 : ℕ) < x4.rank := Nat.lt_of_not_ge hle
    obtain ⟨x11, x12, x13, hrect, hbound, _⟩ := hB x2 x3 x4 hx2 hx2' hx3 hbool hr1 hr1000 hgt
    refine ⟨x11, x12, x13, hrect, ?_, lt_of_lt_of_le ha (le_max_left a b)⟩
    have hexp : b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max a b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right a b) hpow_nonneg
    have hrp : Real.rpow (2 : ℝ) (b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max a b * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
