import GBLinnikSelbergDiagonalMass
import GBLinnikSelbergAPFrozen
import GBLinnikWeightedDiagonal
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Real MeasureTheory
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikWeightedDiagonalPNT
open GBLinnikWeightedDiagonal GBLinnikSelbergAPExplicit GBLinnikSelbergFiniteMellin
open GBLinnikSelbergMainMass GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticCompletedZeros

theorem mass_zero (N : ℕ) : mainMass N 0 = (3/8:ℝ)*N := by
  unfold mainMass
  have hz : shift N 0=0 := by unfold shift; norm_num
  rw [hz,sub_zero,GBLinnikSelbergDiagonalMass.taper_zero,mul_comm]


lemma Czero_one : Czero 1+1/40≤9 := by
  have hL : Real.log (13/2:ℝ)≤2 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    conv_rhs => rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (show (27/10:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) 2
    exact (by norm_num : (13/2:ℝ)≤(27/10)^2).trans h
  unfold Czero rowBudget
  rw [max_eq_right (by norm_num)]
  norm_num only [Nat.cast_one,one_mul,abs_of_nonneg (show (0:ℝ)≤5/2 by norm_num),
    show (5/2+4:ℝ)=13/2 by norm_num]
  linarith only [hL]

theorem vmDiagonal_le (hGRH : rightNonvanishing) {N : ℕ}
    (hN : 10^22≤N) : vmDiagonal N ≤ (3/8:ℝ)*N+9*Real.sqrt N := by
  have : NeZero (1:ℕ) := ⟨by decide⟩
  have h := GBLinnikSelbergAPFrozen.shifted_AP (q:=1) (h:=0) (by simp) hGRH hN
    (by omega) (by omega) (by norm_num [shift])
  have he : (∑ n ∈ GBLinnikSelbergFiniteMellin.support N 0, if 1∣n+0 then Λ n*weightNat N 0 n else 0) =
      vmDiagonal N := by
    unfold GBLinnikSelbergFiniteMellin.support vmDiagonal GBLinnikWeightedCorrelation.support
    simp only [Nat.sub_zero, add_zero, one_dvd, ite_true]
    apply sum_congr rfl
    intro n hn
    simp only [weightNat,shift,taper,GBLinnikSelbergMellinIBP.f,Nat.cast_zero,zero_div,add_zero,
      Complex.ofReal_re]
  rw [he,show ((1:ℕ).totient:ℝ)=1 by simp,div_one,mass_zero] at h
  have hI := (abs_le.mp h).2
  have hC := mul_le_mul_of_nonneg_right Czero_one (Real.sqrt_nonneg (N:ℝ))
  linarith only [hI,hC]

theorem corr_diagonal_le (hGRH : rightNonvanishing) {N : ℕ} (hN : 10^22≤N) :
    GBLinnikWeightedCorrelation.corr N 0 ≤ Real.log N*((3/8:ℝ)*N+9*Real.sqrt N) :=
  (diag_le_vm N).trans (mul_le_mul_of_nonneg_left (vmDiagonal_le hGRH hN) (Real.log_natCast_nonneg _))

end GBLinnikWeightedDiagonalPNT
#print axioms GBLinnikWeightedDiagonalPNT.corr_diagonal_le
