import Mathlib

/-!
Real-to-ceiling bridge on the window `(10^8, 10^12]`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`[e, ∞)`, and `c / log t` is antitone there because `c > 0` and `log t > 0`.  Since
`x ≤ ⌈x⌉₊` and `⌈x⌉₊` is an integer with `x > 10^8`, the ceiling stays in the integer window
`(10^8, 10^12]`.
-/

namespace Conjectures.Cuts.Task01d96ae778477a17079c7344_aux

theorem main_term_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log (Real.log a) - 2964e-9 / Real.log a ≤
      Real.log (Real.log b) - 2964e-9 / Real.log b := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have ha1 : 1 ≤ a := ha.le
  have hb1 : 1 ≤ b := hb.le
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hla_pos : 0 < Real.log a := Real.log_pos ha
  have hlb_pos : 0 < Real.log b := Real.log_pos hb
  have hloglog : Real.log (Real.log a) ≤ Real.log (Real.log b) := Real.log_le_log hla_pos hlog
  have hdiv : 2964e-9 / Real.log b ≤ 2964e-9 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla_pos hlog
  linarith

end Conjectures.Cuts.Task01d96ae778477a17079c7344_aux

theorem Conjectures.Cuts.Task01d96ae778477a17079c7344 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      (10 : ℕ) ^ (8 : ℕ) < ⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) ∧
      Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
        Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1 hx2
  have hx1_pos : 0 < x1 := by linarith
  have hceil_le : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have h8 : (10 : ℕ) ^ (8 : ℕ) < ⌈x1⌉₊ := by
    have h : ((10 : ℕ) ^ (8 : ℕ) : ℝ) < (⌈x1⌉₊ : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have h12 : ⌈x1⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hx2
  refine ⟨h8, h12, ?_⟩
  have h1 : 1 < x1 := by linarith
  exact Conjectures.Cuts.Task01d96ae778477a17079c7344_aux.main_term_mono h1 hceil_le
