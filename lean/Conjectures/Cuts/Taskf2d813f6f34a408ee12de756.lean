import Mathlib

open scoped BigOperators

/-!
# Large range of the major-arc exponential sum

The statement bounds the von Mangoldt exponential sum at a frequency `x10` which is a rational
`x9 / x6` up to `1 / (x6 √x5)`, by `x5 ^ x1 * x5 / √M`, where
`M = max x6 (x6 * x5 * |x10 - x9 / x6|)` and `M ≥ x5 ^ (5 / 12)`.

The hypotheses already pin `M` from above as well: `x6 ^ 2 ≤ x5` gives `x6 ≤ √x5`, and the
approximation hypothesis gives `x6 * x5 * |x10 - x9 / x6| ≤ x5 * (x6 * (1 / (x6 √x5))) = √x5`.
Hence `M ≤ √x5`, so `√M ≤ x5 ^ (1 / 4)` and the right-hand side is at least
`x5 ^ (x1 + 3 / 4)`.  On the other hand the sum is trivially bounded by its absolute-value sum
`∑ Λ n ≤ x5 * log x5`, and `log x5 ≤ x5 ^ (3 / 4)` for large `x5`.  Since `x1 > 1`, the chain
`x5 * log x5 ≤ x5 ^ (7 / 4) ≤ x5 ^ (x1 + 3 / 4)` closes the bound.  No cancellation is needed:
the large-range statement is a consequence of the trivial bound together with the fact that the
denominator `√M` can never exceed `x5 ^ (1 / 4)` in the admissible range.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.  Mathlib only; no other module is used.
-/

namespace Conjectures.Cuts.Taskf2d813f6f34a408ee12de756_aux

/-- Eventually `log n ≤ n ^ (3 / 4)`. -/
lemma log_le_rpow_three_quarters :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 8 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp htend (8 / 3)
  refine ⟨max N0 2, fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h38 : (8 / 3 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := hN0 n hn0
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) / (3 / 8 : ℝ) :=
    Real.log_le_rpow_div hpos.le (by norm_num)
  have hrw : (n : ℝ) ^ (3 / 8 : ℝ) / (3 / 8 : ℝ) = (8 / 3 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by ring
  have hp : 0 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hpos.le _
  have hmul : (8 / 3 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) ≤
      (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_right h38 hp
  have hadd : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hpos]
    congr 1
    norm_num
  linarith

/-- The exponential of a purely imaginary argument has norm one. -/
lemma norm_exp_ofReal_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The absolute-value sum of the von Mangoldt exponential sum is at most `x5 * log x5`. -/
lemma norm_mangoldt_exp_sum_le (x5 : ℕ) (h5 : 1 ≤ x5) (t : ℝ) :
    ‖∑ n ∈ Finset.range x5, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (((2 : ℝ) * Real.pi * (n : ℝ) * t : ℝ) * Complex.I)‖ ≤
      (x5 : ℝ) * Real.log (x5 : ℝ) := by
  calc ‖∑ n ∈ Finset.range x5, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (((2 : ℝ) * Real.pi * (n : ℝ) * t : ℝ) * Complex.I)‖
      ≤ ∑ n ∈ Finset.range x5, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (((2 : ℝ) * Real.pi * (n : ℝ) * t : ℝ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range x5, (ArithmeticFunction.vonMangoldt n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑ _n ∈ Finset.range x5, Real.log (x5 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' : n < x5 := Finset.mem_range.mp hn
        calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (x5 : ℝ) := by
              rcases Nat.eq_zero_or_pos n with rfl | hn0
              · rw [Nat.cast_zero, Real.log_zero]
                exact Real.log_nonneg (by exact_mod_cast h5)
              · exact Real.log_le_log (by positivity) (by exact_mod_cast hn'.le)
    _ = (x5 : ℝ) * Real.log (x5 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Conjectures.Cuts.Taskf2d813f6f34a408ee12de756_aux

open Conjectures.Cuts.Taskf2d813f6f34a408ee12de756_aux

theorem Conjectures.Cuts.Taskf2d813f6f34a408ee12de756 :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → ∀ (x9 : ℤ) (x10 : ℝ), (0 : ℕ) < x6 → x6 ^ (2 : ℕ) ≤ x5 → x9.natAbs.Coprime x6 → |x10 - ↑x9 / ↑x6| ≤ (1 : ℝ) / (↑x6 * √↑x5) → ↑x5 ^ (5 / 12 : ℝ) ≤ Max.max (↑x6) (↑x6 * ↑x5 * |x10 - ↑x9 / ↑x6|) → ‖∑ x16 ∈ Finset.range x5, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x10) * Complex.I)‖ ≤ ↑x5 ^ x1 * ↑x5 / √(Max.max (↑x6) (↑x6 * ↑x5 * |x10 - ↑x9 / ↑x6|)) := by
  intro x1 hx1 _
  obtain ⟨N0, hN0⟩ := log_le_rpow_three_quarters
  refine ⟨max N0 2, ?_⟩
  intro x5 x6 hx5 hx5two x9 x10 hx6 hsq _ hnear hbig
  have hN5 : N0 ≤ x5 := le_trans (le_max_left _ _) hx5
  have h5two : 2 ≤ x5 := le_trans (le_max_right _ _) hx5
  have h5one : 1 ≤ x5 := by omega
  have h5pos : (0 : ℝ) < (x5 : ℝ) := by positivity
  have h5ge1 : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast h5one
  have h6pos : (0 : ℝ) < (x6 : ℝ) := by exact_mod_cast hx6
  have hsqr : (x6 : ℝ) ^ 2 ≤ (x5 : ℝ) := by exact_mod_cast hsq
  have hsqrtpos : 0 < Real.sqrt (x5 : ℝ) := Real.sqrt_pos.mpr h5pos
  have hx6le : (x6 : ℝ) ≤ Real.sqrt (x5 : ℝ) := (Real.le_sqrt h6pos.le h5pos.le).mpr hsqr
  have hsecond : (x6 : ℝ) * (x5 : ℝ) * |x10 - (x9 : ℝ) / (x6 : ℝ)| ≤ Real.sqrt (x5 : ℝ) := by
    have h1 : (x6 : ℝ) * (x5 : ℝ) * |x10 - (x9 : ℝ) / (x6 : ℝ)| ≤
        (x6 : ℝ) * (x5 : ℝ) * (1 / ((x6 : ℝ) * Real.sqrt (x5 : ℝ))) :=
      mul_le_mul_of_nonneg_left hnear (by positivity)
    have h2 : (x6 : ℝ) * (x5 : ℝ) * (1 / ((x6 : ℝ) * Real.sqrt (x5 : ℝ))) =
        (x5 : ℝ) / Real.sqrt (x5 : ℝ) := by
      field_simp [h6pos.ne', hsqrtpos.ne']
    have h3 : (x5 : ℝ) / Real.sqrt (x5 : ℝ) = Real.sqrt (x5 : ℝ) := by
      rw [div_eq_iff hsqrtpos.ne', Real.mul_self_sqrt h5pos.le]
    linarith
  have hMle : Max.max (x6 : ℝ) ((x6 : ℝ) * (x5 : ℝ) * |x10 - (x9 : ℝ) / (x6 : ℝ)|) ≤
      Real.sqrt (x5 : ℝ) := max_le hx6le hsecond
  have hMpos : 0 < Max.max (x6 : ℝ) ((x6 : ℝ) * (x5 : ℝ) * |x10 - (x9 : ℝ) / (x6 : ℝ)|) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h5pos (5 / 12)) hbig
  have hpow : ((x5 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (x5 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h5pos.le, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hMsqrt : Real.sqrt (Max.max (x6 : ℝ) ((x6 : ℝ) * (x5 : ℝ) *
      |x10 - (x9 : ℝ) / (x6 : ℝ)|)) ≤ (x5 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg h5pos.le _, ?_⟩
    rw [hpow]
    exact hMle
  have hlog : Real.log (x5 : ℝ) ≤ (x5 : ℝ) ^ (3 / 4 : ℝ) := hN0 x5 hN5
  have hC : (x5 : ℝ) * (x5 : ℝ) ^ (3 / 4 : ℝ) = (x5 : ℝ) ^ (7 / 4 : ℝ) := by
    have hadd := Real.rpow_add h5pos (1 : ℝ) (3 / 4 : ℝ)
    rw [Real.rpow_one] at hadd
    norm_num at hadd
    exact hadd.symm
  have hD : (x5 : ℝ) ^ (7 / 4 : ℝ) ≤ (x5 : ℝ) ^ (x1 + 3 / 4) :=
    Real.rpow_le_rpow_of_exponent_le h5ge1 (by linarith)
  have hE : (x5 : ℝ) ^ (x1 + 3 / 4) = (x5 : ℝ) ^ x1 * (x5 : ℝ) / (x5 : ℝ) ^ (1 / 4 : ℝ) := by
    have h34 : (x5 : ℝ) ^ (3 / 4 : ℝ) = (x5 : ℝ) / (x5 : ℝ) ^ (1 / 4 : ℝ) := by
      have hsub := Real.rpow_sub h5pos (1 : ℝ) (1 / 4 : ℝ)
      rw [Real.rpow_one] at hsub
      norm_num at hsub
      exact hsub
    rw [Real.rpow_add h5pos, h34]
    ring
  have hnum : 0 ≤ (x5 : ℝ) ^ x1 * (x5 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg h5pos.le _) (Nat.cast_nonneg _)
  have hF : (x5 : ℝ) ^ x1 * (x5 : ℝ) / (x5 : ℝ) ^ (1 / 4 : ℝ) ≤
      (x5 : ℝ) ^ x1 * (x5 : ℝ) /
        Real.sqrt (Max.max (x6 : ℝ) ((x6 : ℝ) * (x5 : ℝ) *
          |x10 - (x9 : ℝ) / (x6 : ℝ)|)) :=
    div_le_div_of_nonneg_left hnum (Real.sqrt_pos.mpr hMpos) hMsqrt
  calc ‖∑ x16 ∈ Finset.range x5, ((ArithmeticFunction.vonMangoldt x16 : ℝ) : ℂ) *
        Complex.exp (((2 : ℝ) * Real.pi * (x16 : ℝ) * x10 : ℝ) * Complex.I)‖
      ≤ (x5 : ℝ) * Real.log (x5 : ℝ) := norm_mangoldt_exp_sum_le x5 h5one x10
    _ ≤ (x5 : ℝ) * (x5 : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = (x5 : ℝ) ^ (7 / 4 : ℝ) := hC
    _ ≤ (x5 : ℝ) ^ (x1 + 3 / 4) := hD
    _ = (x5 : ℝ) ^ x1 * (x5 : ℝ) / (x5 : ℝ) ^ (1 / 4 : ℝ) := hE
    _ ≤ (x5 : ℝ) ^ x1 * (x5 : ℝ) /
        Real.sqrt (Max.max (x6 : ℝ) ((x6 : ℝ) * (x5 : ℝ) *
          |x10 - (x9 : ℝ) / (x6 : ℝ)|)) := hF
