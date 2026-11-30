import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Task2ff3ed94be8407498ca0eb34 : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x7 : ℝ) → ∀ (x11 x12 x13 : ℕ), (1 : ℕ) ≤ x13 → (↑x13 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x1 → x11 < x13 → x12 < x13 → x11.Coprime x13 → x12.Coprime x13 → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x21 ∈ Finset.Icc (x6 - x7) x6 | Even x21 ∧ x21 % x13 = (x11 + x12) % x13 ∧ (0 : ℕ) < {x22 ∈ Finset.range (x21 + (1 : ℕ)) | Nat.Prime x22 ∧ Nat.Prime (x21 - x22)}.card ∧ ¬(0 : ℕ) < {x22 ∈ Finset.range (x21 + (1 : ℕ)) | Nat.Prime x22 ∧ Nat.Prime (x21 - x22) ∧ x22 % x13 = x11 ∧ (x21 - x22) % x13 = x12}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ)) := by
  intro _ ε _
  refine ⟨2, zero_lt_two, 1, ?_⟩
  intro X H hX hHX hH a b q _ _ _ _ _ _ _
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hHpos : 0 < H := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hXpos _).trans_le hH)
  have hcard : (Finset.Icc (X - H) X).card ≤ 2 * H := by
    rw [Nat.card_Icc]
    omega
  simp only [pow_zero, div_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans hcard
