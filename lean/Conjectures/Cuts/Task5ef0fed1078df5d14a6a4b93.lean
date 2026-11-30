import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum

-- Both the log-log term and the negative reciprocal term increase above one.

theorem Conjectures.Cuts.Task5ef0fed1078df5d14a6a4b93 : (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (10 : ℕ) ^ (15 : ℕ) < ⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (19 : ℕ) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊) := by
  intro x hlo hhi
  refine ⟨Nat.lt_ceil.mpr (by exact_mod_cast hlo), Nat.ceil_le.mpr (by exact_mod_cast hhi), ?_⟩
  have hx : (1 : ℝ) < x := (by norm_num : (1 : ℝ) < (10 : ℝ) ^ (15 : ℕ)).trans hlo
  have hlogPos : 0 < Real.log x := Real.log_pos hx
  have hlog : Real.log x ≤ Real.log (⌈x⌉₊ : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hx) (Nat.le_ceil x)
  apply sub_le_sub (Real.log_le_log hlogPos hlog)
  exact div_le_div_of_nonneg_left (by norm_num) hlogPos hlog
