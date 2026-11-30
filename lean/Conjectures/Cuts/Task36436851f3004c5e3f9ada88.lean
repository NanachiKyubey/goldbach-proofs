import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem Conjectures.Cuts.Task36436851f3004c5e3f9ada88 : (∀ (x1 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x1 → ∑ x3 ∈ Finset.Icc (1 : ℕ) x1 with Nat.Prime x3, (1 : ℝ) / ↑x3 - ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ 4e-9 / Real.log ↑x1) := by
  intro n hn
  have hbig : (10 : ℝ)^15 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hbig]
  have hn1 : 1 < (n : ℝ) := by linarith only [hbig]
  have hlogpos := Real.log_pos hn1
  have hbase : Real.log ((10 : ℝ)^15) ≤ 150 := by
    rw [Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (10 : ℝ))
    norm_num
    linarith
  have hratio := Real.log_le_sub_one_of_pos
    (div_pos hn0 (by norm_num : 0 < (10 : ℝ)^15))
  rw [Real.log_div hn0.ne' (by norm_num)] at hratio
  have hlog : Real.log (n : ℝ) ≤ 4e-9 * (n : ℝ) := by
    norm_num1 at hratio hbase hbig ⊢
    linarith only [hratio, hbase, hbig]
  have hinv : 1 / (n : ℝ) ≤ 4e-9 / Real.log (n : ℝ) :=
    (div_le_div_iff₀ hn0 hlogpos).2 (by simpa using hlog)
  have hs : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hi⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hi, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  rw [hs]
  simp only [Finset.sum_filter, Finset.sum_range_succ, add_sub_cancel_left]
  split
  · exact hinv
  · exact div_nonneg (by norm_num) hlogpos.le
