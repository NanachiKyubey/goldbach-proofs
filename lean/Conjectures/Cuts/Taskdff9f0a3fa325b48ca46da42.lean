import Mathlib

/-!
# Cut `L-goldbach-cut-dff9f0a3fa325b48ca46da42`

A cheap natural-number log-power comparison: for naturals `x1 ≥ 2`, `x2 ≥ 1`, the
inequality `x1 ^ x2 ≤ x3` implies `x2 * log x1 ≤ log x3` in `ℝ`.

Method (elementary; Mathlib only):

* cast the power inequality to `ℝ`: `(x1 : ℝ) ^ x2 ≤ (x3 : ℝ)`;
* `(x1 : ℝ) ^ x2 > 0` since `x1 ≥ 2`, so monotonicity of `Real.log` gives
  `log ((x1 : ℝ) ^ x2) ≤ log (x3 : ℝ)`;
* `Real.log_pow` rewrites the left-hand side as `x2 * log x1`, which is exactly the
  claimed inequality.

Quantifiers: `∀ x1 x2 x3 : ℕ` with the three hypotheses used as stated; no hypothesis
is weakened and nothing is vacuous.
-/

theorem Conjectures.Cuts.Taskdff9f0a3fa325b48ca46da42 :
    ∀ (x1 x2 x3 : ℕ), (2 : ℕ) ≤ x1 → (1 : ℕ) ≤ x2 → x1 ^ x2 ≤ x3 →
      ↑x2 * Real.log ↑x1 ≤ Real.log ↑x3 := by
  intro x1 x2 x3 h1 h2 h3
  have hx1 : (1 : ℝ) < (x1 : ℝ) := by exact_mod_cast (by omega : 1 < x1)
  have hpowpos : (0 : ℝ) < (x1 : ℝ) ^ x2 := by positivity
  have hpowle : (x1 : ℝ) ^ x2 ≤ (x3 : ℝ) := by exact_mod_cast h3
  have hlog : Real.log ((x1 : ℝ) ^ x2) ≤ Real.log (x3 : ℝ) := Real.log_le_log hpowpos hpowle
  rw [Real.log_pow] at hlog
  exact hlog
