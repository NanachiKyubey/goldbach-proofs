import Conjectures.Cuts.Taskae971b73dde6b5019af37380
import Mathlib

/-
Provenance: this target is a corollary of the already verified module
Conjectures.Cuts.Taskae971b73dde6b5019af37380 (Goldbach exception set on long windows).
That theorem assumes H at least X^(1/18 + eps) together with H at least X^(1/2).
The present target assumes the stronger lower bound H at least X^(7/120 + eps), and since
1/18 <= 7/120 the older hypothesis follows as soon as the base X is at least one.
The base bound is secured by replacing the threshold x5 with x5 + 2, which is admissible
because the quantified threshold is existentially chosen here.
-/

theorem Conjectures.Cuts.Task8cc72808f0d3aa8f7e50ac75 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  obtain ⟨x4, hx4, x5, hx5⟩ :=
    Conjectures.Cuts.Taskae971b73dde6b5019af37380 x1 hx1 x3
  refine ⟨x4, hx4, x5 + 2, ?_⟩
  intro x6 x7 h6 h7 hbig hsqrt
  have hx5le : x5 ≤ x6 := by omega
  have hbase : (1 : ℝ) ≤ (↑x6 : ℝ) := by
    have h2 : (2 : ℝ) ≤ (↑x6 : ℝ) := by
      have h6' : 2 ≤ x6 := by omega
      exact_mod_cast h6'
    linarith
  have hexp : (1 / 18 : ℝ) + x1 ≤ (7 / 120 : ℝ) + x1 := by linarith
  have hstep : (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  exact hx5 x6 x7 hx5le h7 (le_trans hstep hbig) hsqrt
