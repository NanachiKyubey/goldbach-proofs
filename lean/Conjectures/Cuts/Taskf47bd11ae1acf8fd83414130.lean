import Mathlib

/-!
# Cut premise of `L-joshi-abc-cut-f47bd11ae1acf8fd83414130`

Elementary comparison: for positive naturals `x1`, `x2`,
`log (x1 + x2) ≤ log (16 * (x1 ^ 2 + x1 * x2 + x2 ^ 2)) / 2`.

Indeed `(x1 + x2) ^ 2 ≤ 16 * (x1 ^ 2 + x1 * x2 + x2 ^ 2)` since
`x1 ^ 2 + 2 * x1 * x2 + x2 ^ 2 ≤ 16 * x1 ^ 2 + 16 * x1 * x2 + 16 * x2 ^ 2`,
and `log ((x1 + x2) ^ 2) = 2 * log (x1 + x2)`.  Monotonicity of `Real.log` on
`(0, ∞)` then finishes the proof.
-/

theorem Conjectures.Cuts.Taskf47bd11ae1acf8fd83414130 :
    ∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → (0 : ℕ) < x2 →
      Real.log (↑x1 + ↑x2) ≤
        Real.log ((16 : ℝ) * (↑x1 ^ (2 : ℕ) + ↑x1 * ↑x2 + ↑x2 ^ (2 : ℕ))) / (2 : ℝ) := by
  intro x1 x2 h1 h2
  have hx1 : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast h1
  have hx2 : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (x1 : ℝ) + (x2 : ℝ) := by linarith
  have hQ : (0 : ℝ) < (16 : ℝ) * ((x1 : ℝ) ^ (2 : ℕ) + (x1 : ℝ) * (x2 : ℝ) + (x2 : ℝ) ^ (2 : ℕ)) := by
    positivity
  have hle : ((x1 : ℝ) + (x2 : ℝ)) ^ (2 : ℕ) ≤
      (16 : ℝ) * ((x1 : ℝ) ^ (2 : ℕ) + (x1 : ℝ) * (x2 : ℝ) + (x2 : ℝ) ^ (2 : ℕ)) := by
    nlinarith
  have hlog : Real.log (((x1 : ℝ) + (x2 : ℝ)) ^ (2 : ℕ)) ≤
      Real.log ((16 : ℝ) * ((x1 : ℝ) ^ (2 : ℕ) + (x1 : ℝ) * (x2 : ℝ) + (x2 : ℝ) ^ (2 : ℕ))) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  norm_num at hlog
  rw [le_div_iff₀ (by norm_num)]
  linarith
