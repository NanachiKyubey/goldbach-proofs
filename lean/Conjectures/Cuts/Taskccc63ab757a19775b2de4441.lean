import Mathlib

namespace Conjectures.Cuts.Taskccc63ab757a19775b2de4441_aux

lemma vacuous {x1 : ℝ} (hx1 : (1 : ℝ) < x1) {x7 x8 : ℕ} (h7 : 2 ≤ x7)
    (hle : x8 ≤ x7) (hpow : (↑x7 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x8 : ℝ)) : False := by
  have h1 : (1 : ℝ) < (↑x7 : ℝ) := by exact_mod_cast (by omega : 1 < x7)
  have he : (1 : ℝ) < (1 / 18 : ℝ) + x1 := by linarith
  have hlt : (↑x7 : ℝ) ^ (1 : ℝ) < (↑x7 : ℝ) ^ ((1 / 18 : ℝ) + x1) :=
    Real.rpow_lt_rpow_of_exponent_lt h1 he
  rw [Real.rpow_one] at hlt
  have hx8 : (↑x8 : ℝ) ≤ (↑x7 : ℝ) := by exact_mod_cast hle
  linarith

end Conjectures.Cuts.Taskccc63ab757a19775b2de4441_aux

theorem Conjectures.Cuts.Taskccc63ab757a19775b2de4441 :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) (x7 - x8 / (2 : ℕ)) | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := by
  intro x1 hx1 _ x4
  refine ⟨1, one_pos, 2, ?_⟩
  intro x7 x8 hx6 hle hpow
  exact (Conjectures.Cuts.Taskccc63ab757a19775b2de4441_aux.vacuous hx1 hx6 hle hpow).elim
