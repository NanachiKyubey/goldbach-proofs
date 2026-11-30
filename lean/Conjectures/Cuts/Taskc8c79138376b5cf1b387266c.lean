import Mathlib

/-!
# Premise 3/3 of the cut `L-goldbach-cut-35d05a47eb26f61a1d223d68`

For every natural number `x1 ≥ 2`, with `x3 = Icc (x1 / 4 + 1) (x1 / 2)`,

  `x1 * 2 ^ x1 / 16 ≤ ∑ x4 ∈ x3, (2 ^ x1 - 2 ^ x4)`.

Elementary estimate.  For `x1 ≥ 4` the interval `x3` is nonempty and has
`(x1 / 2) - (x1 / 4)` elements, and each of its members `x4` satisfies
`x4 ≤ x1 / 2 ≤ x1 - 2`, so `2 ^ x4 ≤ 2 ^ (x1 - 2) = 2 ^ x1 / 4` and each summand is at
least `(3 / 4) * 2 ^ x1`.  Since `x1 ≤ 12 * ((x1 / 2) - (x1 / 4))` (floor arithmetic), the
sum is at least `((x1 / 2) - (x1 / 4)) * (3 / 4) * 2 ^ x1 ≥ x1 * 2 ^ x1 / 16`.
The two remaining values `x1 = 2, 3` have `x3 = {1}` and are checked directly.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Taskc8c79138376b5cf1b387266c_aux

theorem dyadic_band_mass :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 →
      (↑x1 * (2 : ℝ) ^ x1 / (16 : ℝ) ≤
        ∑ x4 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)),
          ((2 : ℝ) ^ x1 - (2 : ℝ) ^ x4)) := by
  intro x1 hx1
  by_cases h : x1 ≤ 3
  · interval_cases x1
    · have hI : Finset.Icc (2 / 4 + 1) (2 / 2 : ℕ) = {1} := by decide
      rw [hI]; norm_num
    · have hI : Finset.Icc (3 / 4 + 1) (3 / 2 : ℕ) = {1} := by decide
      rw [hI]; norm_num
  · have h4 : 4 ≤ x1 := by omega
    have hab : x1 / 4 + 1 ≤ x1 / 2 := by omega
    have hcard : x1 ≤ 12 * (x1 / 2 - x1 / 4) := by omega
    have hterm : ∀ x4 ∈ Finset.Icc (x1 / 4 + 1) (x1 / 2),
        (3 : ℝ) / 4 * (2 : ℝ) ^ x1 ≤ (2 : ℝ) ^ x1 - (2 : ℝ) ^ x4 := by
      intro x4 hx4
      have hx4b : x4 ≤ x1 / 2 := (Finset.mem_Icc.mp hx4).2
      have hx4' : x4 ≤ x1 - 2 := by omega
      have hpow : (2 : ℝ) ^ x4 ≤ (2 : ℝ) ^ (x1 - 2) :=
        pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hx4')
      have hsplit : (2 : ℝ) ^ x1 = (2 : ℝ) ^ (x1 - 2) * 4 := by
        have hx : x1 - 2 + 2 = x1 := by omega
        rw [← hx, pow_add]; norm_num
      linarith
    have hsum : ((Finset.Icc (x1 / 4 + 1) (x1 / 2)).card : ℝ) * ((3 : ℝ) / 4 * (2 : ℝ) ^ x1) ≤
        ∑ x4 ∈ Finset.Icc (x1 / 4 + 1) (x1 / 2), ((2 : ℝ) ^ x1 - (2 : ℝ) ^ x4) := by
      calc ((Finset.Icc (x1 / 4 + 1) (x1 / 2)).card : ℝ) * ((3 : ℝ) / 4 * (2 : ℝ) ^ x1)
          = ∑ _x4 ∈ Finset.Icc (x1 / 4 + 1) (x1 / 2), ((3 : ℝ) / 4 * (2 : ℝ) ^ x1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x4 ∈ Finset.Icc (x1 / 4 + 1) (x1 / 2), ((2 : ℝ) ^ x1 - (2 : ℝ) ^ x4) :=
            Finset.sum_le_sum hterm
    have hcd : (Finset.Icc (x1 / 4 + 1) (x1 / 2)).card = x1 / 2 - x1 / 4 := by
      rw [Nat.card_Icc]; omega
    have hP : (0 : ℝ) < (2 : ℝ) ^ x1 := by positivity
    have hc : (x1 : ℝ) ≤ 12 * ((x1 / 2 - x1 / 4 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hmul : (x1 : ℝ) * (2 : ℝ) ^ x1 ≤ 12 * ((x1 / 2 - x1 / 4 : ℕ) : ℝ) * (2 : ℝ) ^ x1 :=
      mul_le_mul_of_nonneg_right hc (le_of_lt hP)
    have hfin : (x1 : ℝ) * (2 : ℝ) ^ x1 / 16 ≤
        ((x1 / 2 - x1 / 4 : ℕ) : ℝ) * ((3 : ℝ) / 4 * (2 : ℝ) ^ x1) := by
      linarith
    rw [hcd] at hsum
    linarith

end Conjectures.Cuts.Taskc8c79138376b5cf1b387266c_aux

theorem Conjectures.Cuts.Taskc8c79138376b5cf1b387266c :
    ∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     have x3 : Finset ℕ := Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ));     ↑x1 * (2 : ℝ) ^ x1 / (16 : ℝ) ≤ ∑ x4 ∈ x3, ((2 : ℝ) ^ x1 - (2 : ℝ) ^ x4) := by
  intro x1 hx1
  exact Conjectures.Cuts.Taskc8c79138376b5cf1b387266c_aux.dyadic_band_mass x1 hx1
