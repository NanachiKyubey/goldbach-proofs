import Goldbach.Barrier2Prefix
import Mathlib.Algebra.BigOperators.Module

/-! # Abel summation and the reciprocal statistic -/

namespace Goldbach.Barrier2

open Finset

private lemma abel_bound_from (a f : ℕ → ℝ) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hzero : ∀ n < m, a n = 0) {B : ℝ}
    (hprefix : ∀ y ≤ N, |∑ n ∈ Icc 1 y, a n| ≤ B) :
    |∑ n ∈ Icc 1 N, a n * f n| ≤ B * (|f N| + ∑ n ∈ Ico m N, |f (n + 1) - f n|) := by
  have hsum (y : ℕ) : ∑ n ∈ range (y + 1), a n = ∑ n ∈ Icc 1 y, a n := by
    have hr : range (y + 1) = insert 0 (Icc 1 y) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hr, sum_insert (by simp), hzero 0 hm, zero_add]
  have hfirst : ∑ n ∈ range m, a n = 0 := sum_eq_zero fun n hn => hzero n (mem_range.mp hn)
  have hcut : ∑ n ∈ Icc 1 N, a n * f n = ∑ n ∈ Ico m (N + 1), f n • a n := by
    simp only [smul_eq_mul, mul_comm (f _) (a _)]
    rw [Ico_add_one_right_eq_Icc]
    symm
    refine sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨hm.trans h₁, h₂⟩
    · have hnN := (mem_Icc.mp hn).2
      rw [hzero n (by simpa [mem_Icc, hnN] using hnot), zero_mul]
  rw [hcut, sum_Ico_by_parts f a (Nat.lt_succ_of_le hmN), Nat.succ_sub_one, hfirst, smul_zero, sub_zero]
  refine (abs_sub _ _).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_))
  · rw [smul_eq_mul, abs_mul, hsum, mul_comm |f N|]
    exact mul_le_mul_of_nonneg_right (hprefix N le_rfl) (abs_nonneg _)
  · rw [smul_eq_mul, abs_mul, hsum, mul_comm |f (n + 1) - f n|]
    exact mul_le_mul_of_nonneg_right (hprefix n (mem_Ico.mp hn).2.le) (abs_nonneg _)

/-- Uniform prefix discrepancy controls every real kernel by its endpoint and variation. -/
theorem weight_smooth {N : ℕ} (hN : 17 ≤ N) (σ : Fin N → Fin 6) (f : ℕ → ℝ) :
    |∑ n ∈ Icc 1 N, (weight N σ n - primeLog n) * f n| ≤
      7 * Real.log N * (|f N| + ∑ n ∈ Ico 1 N, |f (n + 1) - f n|) := by
  refine abel_bound_from (fun n => weight N σ n - primeLog n) f le_rfl (by omega) ?_
    (fun _ hy => weight_prefix hy σ)
  intro n hn
  exact sub_eq_zero.mpr (weight_exact hN σ (by omega))

/-- On the exact prefix the errors vanish. The total variation of `1/n` on the remaining
interval, plus its final value, is `1/(cutoff+1)`. -/
theorem weight_mertens {N : ℕ} (hN : 17 ≤ N) (σ : Fin N → Fin 6) :
    |∑ n ∈ Icc 1 N, (weight N σ n - primeLog n) / (n : ℝ)| ≤
      7 * Real.log N / ((barrier2Cutoff N : ℝ) + 1) := by
  let m := barrier2Cutoff N + 1
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmN : m ≤ N := by have := barrier2Cutoff_le N; dsimp [m]; omega
  have hz : ∀ n < m, weight N σ n - primeLog n = 0 := fun n hn =>
    sub_eq_zero.mpr (weight_exact hN σ (Nat.lt_succ_iff.mp hn))
  have hvar : (∑ n ∈ Ico m N, |f (n + 1) - f n|) = f m - f N := by
    calc (∑ n ∈ Ico m N, |f (n + 1) - f n|) = -(∑ n ∈ Ico m N, (f (n + 1) - f n)) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun n hn => ?_
          have hn : 0 < n := hm.trans (mem_Ico.mp hn).1
          have hf : f (n + 1) ≤ f n := one_div_le_one_div_of_le
            (by exact_mod_cast hn) (by exact_mod_cast n.le_succ)
          exact abs_of_nonpos (sub_nonpos.mpr hf)
      _ = f m - f N := by rw [sum_Ico_sub (f := f) hmN]; ring
  have h := abel_bound_from (fun n => weight N σ n - primeLog n) f hm hmN hz
    (fun _ hy => weight_prefix hy σ)
  rw [hvar, abs_of_nonneg (show 0 ≤ f N by dsimp [f]; positivity), add_sub_cancel] at h
  simpa [f, m, div_eq_mul_inv] using h

end Goldbach.Barrier2
