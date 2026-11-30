import GBLinnikMinorRationalCaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace GBLinnikMinorRationalCaps
open Real

private theorem rpow_fourth_of_fourth {x : ℝ} (hx : 0 ≤ x) : (x^4)^(1/4:ℝ)=x := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx]
  norm_num

theorem root_bounds {r : Row} (hr : r.good) {N : ℕ} (hlo : r.lo ≤ N) (hhi : N ≤ r.hi) :
    (r.rootLo:ℝ) ≤ (N:ℝ)^(1/4:ℝ) ∧ (N:ℝ)^(1/4:ℝ) ≤ r.rootHi := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂,_⟩ := hr
  have hb : ((r.rootLo:ℝ)^4)≤N := by exact_mod_cast h₁.trans hlo
  have ht : (N:ℝ)≤((r.rootHi:ℝ)^4) := by exact_mod_cast hhi.trans h₂
  have hb' := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hb (by norm_num : (0:ℝ)≤1/4)
  have ht' := Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num : (0:ℝ)≤1/4)
  rw [rpow_fourth_of_fourth (Nat.cast_nonneg _)] at hb' ht'
  exact ⟨hb',ht'⟩

theorem log_bounds {r : Row} (hr : r.good) {N : ℕ} (hlo : r.lo ≤ N) (hhi : N ≤ r.hi) :
    (r.logLo:ℝ) ≤ Real.log N ∧ Real.log N ≤ (r.logHi:ℝ) := by
  obtain ⟨hrlo,_,_,_,_,hB,_,_,_,_,_,_,_,_⟩ := hr
  have hloR : (0:ℝ)<r.lo := Nat.cast_pos.mpr hrlo
  have hNR : (0:ℝ)<N := Nat.cast_pos.mpr (hrlo.trans_le hlo)
  have hX : 0 < (r.lo:ℝ)/(2:ℝ)^r.bLo := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos hX
  rw [inv_div,Real.log_div hloR.ne' (by positivity),Real.log_pow] at hl
  have hC := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r.bLo)
  have hL : (r.logLo:ℝ) ≤ Real.log r.lo := by
    unfold Row.logLo
    push_cast
    linarith only [hl,hC]
  have hℓ : (r.logLo:ℝ) ≤ Real.log N := hL.trans (Real.log_le_log hloR (by exact_mod_cast hlo))
  have hh : (r.hi:ℝ)*(100000:ℝ)^16 ≤ (2:ℝ)^r.bHi*(r.mantHi:ℝ)^16 := by exact_mod_cast hB
  have ht0 : 0 < r.mantHi := by
    by_contra! h
    have e : r.mantHi=0 := by omega
    rw [e] at hB
    have hi : 0<r.hi := hrlo.trans_le (hlo.trans hhi)
    simp at hB
    omega
  let t : ℝ := (r.mantHi:ℝ)/100000
  have ht : 0<t := by unfold t; positivity
  have hHi : (r.hi:ℝ)≤(2:ℝ)^r.bHi*t^16 := by
    unfold t
    rw [div_pow,← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr hh
  have h₀ : (N:ℝ)≤(2:ℝ)^r.bHi*t^16 := (by exact_mod_cast hhi : (N:ℝ)≤r.hi).trans hHi
  have h := Real.log_le_log hNR h₀
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  have hU := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r.bHi)
  have hT := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (by norm_num : (0:ℝ)≤16)
  have hhi' : Real.log N ≤ (r.logHi:ℝ) := by
    unfold Row.logHi
    push_cast
    unfold t at h hT
    linarith only [h,hU,hT]
  exact ⟨hℓ,hhi'⟩

#print axioms root_bounds
#print axioms log_bounds
end GBLinnikMinorRationalCaps
