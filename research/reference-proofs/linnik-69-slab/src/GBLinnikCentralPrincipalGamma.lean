import GBLinnikSmallPhysicalGaussian
import Mathlib.Data.Nat.Factorization.Induction

open MeasureTheory Real Set
namespace GBLinnikCentralPrincipalGamma
open GBLinnikWeilSmallShift GBLinnikSmallHShape GBLinnikSmallJoint
open GBLinnikSmallRowIntegral GBLinnikSmallPadNumeric
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs XiZeros
open GBLinnikMinorConjugatePrincipal
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section

lemma principal_integral_300 :
    Integrable (fun t => pad (H (delta 300)) 8 t * Rprin 300 t) ∧
    (∫ t, pad (H (delta 300)) 8 t * Rprin 300 t) ≤ 140 := by
  let A : ℝ := Real.log (304:ℝ)+47/15
  have hA : A ≤ 9 := by
    have hh : Real.log (304:ℝ) ≤ 5.8 := by
      have he := GBLinnikE2Scalar.e1_bounds.1
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) he 5
      have hex : Real.exp (5:ℝ) = (Real.exp 1)^5 := by
        rw [show (5:ℝ)=(5:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
      have hex' : Real.exp (5.8:ℝ)=Real.exp 5*Real.exp 0.8 := by
        rw [←Real.exp_add]; norm_num
      have hex'' : (2.12:ℝ)≤Real.exp 0.8 := by
        nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.8)]
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<304)).2
      rw [hex',hex]
      exact (show (304:ℝ)≤2.718^5*2.12 by norm_num).trans
        (mul_le_mul hpow hex'' (by norm_num) (by positivity))
    dsimp [A]; linarith
  have hM := bounds_8_mid (U:=300) (by norm_num)
  have hs : √(300:ℝ) ≤ 18 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have h0 : M0 300 8 ≤ 2.4*18 := hM.1.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h1 : M1 300 8 ≤ 1.125*300*18 := hM.2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h := affine_integral (U:=300) (S:=8) (by norm_num) (by norm_num) A (1/300)
  have he : (fun t => pad (H (delta 300)) 8 t*Rprin 300 t) =
      fun t => (1/(2*π))*(pad (H (delta 300)) 8 t*(A+(1/300)*|t|)) := by
    ext t
    unfold Rprin A
    norm_num
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2]
  have hh0 : A * M0 300 8 ≤ 9*(2.4*18) := by
    exact (mul_le_mul_of_nonneg_right hA GBLinnikSmallRowBound.m0_nonneg).trans
      (mul_le_mul_of_nonneg_left h0 (by norm_num))
  have hh1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/300)
  have hc : (1/(2*π):ℝ) ≤ 1/6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.pi_gt_three]
  apply (mul_le_mul_of_nonneg_left (show 2*(A*M0 300 8+1/300*M1 300 8) ≤ 820 by linarith only [hh0,hh1]) (by positivity)).trans
  exact (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ)≤820)).trans (by norm_num)

/-- Fixed U=300 dominates every central-arc residue and its zero row. -/
theorem residue_300 (hGRH : rightNonvanishing) {lam w : ℝ} (hl : 0<lam) (hw : |w|≤300) :
    √(2*lam/π) * ‖∑' z : NontrivialZero,
      (analyticOrderNatAt riemannZeta z.val:ℂ)*K (Z lam w) z.val‖ ≤ 168 := by
  have hd := delta_pos 300
  have hd' := delta_le (U:=300) (by norm_num)
  have ht := actual_principal_transfer hGRH 300 (by norm_num) _ (H_cont hd hd')
    ((H_antitone hd hd').antitoneOn (Ici 0)) (fun t _ => H_nonneg _ t) principal_integral_300.1
  have hb := residue_bound_small hGRH hl hw ht.1
  exact hb.trans (by linarith [ht.2.trans principal_integral_300.2])

lemma Umax_le_300 {q : ℕ} [NeZero q] {Y : ℝ} (_hY : 0<Y)
    (hq : (23/2500:ℝ)*√Y ≤ q) : Umax q Y ≤ 300 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hs := Real.sqrt_nonneg Y
  unfold Umax cD
  apply (div_le_iff₀ hq').mpr
  have hp : 2*π/(23/10:ℝ) ≤ 300*(23/2500:ℝ) := by linarith [Real.pi_lt_d6]
  exact (mul_le_mul_of_nonneg_right hp hs).trans (by linarith [mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤300)])

#print axioms residue_300
end
end GBLinnikCentralPrincipalGamma
