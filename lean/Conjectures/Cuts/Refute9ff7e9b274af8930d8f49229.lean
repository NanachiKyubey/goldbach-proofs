import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Counterexample at k = 2 (n = 4): H = 4 and a single cell, positions 2, 3, 4, 5. The prime
weights are a = (log 2, log 3, 0, log 5) and the reflected weights b = (log 2, 0, 0, 0), so the
cell sum is log 2 · (3 log 2 - log 3 - log 5) / 4 = -log 2 · log (15/8) / 4. Since
log (15/8) ≥ 1 - 8/15 and log 2 > 0.693, this is below -1/16 = -n/64. -/

theorem Conjectures.Cuts.Refute9ff7e9b274af8930d8f49229 : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∀ x2 ≤ (10 : ℕ) ^ (12 : ℕ),   have x4 : ℕ := (2 : ℕ) ^ x2;   have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));   have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));   have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8;   have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => x1 (x7 x8 x9);   have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x4 - x7 x9 x10);   -↑x4 / (64 : ℝ) ≤ ∑ x10 ∈ Finset.range x6, (∑ x11 ∈ Finset.range x5, ∑ x12 ∈ Finset.range x5, (x8 x10 x11 - x8 x10 x12) * (x9 x10 x11 - x9 x10 x12)) / ((2 : ℝ) * ↑x5)) := by
  intro h
  dsimp only at h
  have h2 := h 2 (by norm_num)
  norm_num [Finset.sum_range_succ] at h2
  have hD : Real.log 3 + Real.log 5 - 3 * Real.log 2 = Real.log (15 / 8) := by
    rw [show (15 / 8 : ℝ) = 3 * 5 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlow : 1 - (15 / 8 : ℝ)⁻¹ ≤ Real.log (15 / 8) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hL2 := Real.log_two_gt_d9
  have hDge : (7 / 15 : ℝ) ≤ Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
    rw [hD]
    norm_num at hlow
    linarith
  have key : (0.6931471803 : ℝ) * (7 / 15) ≤ Real.log 2 * (Real.log 3 + Real.log 5 - 3 * Real.log 2) :=
    mul_le_mul hL2.le hDge (by norm_num) (by linarith)
  nlinarith [key, h2]
