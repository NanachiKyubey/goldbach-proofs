import GBLinnikSmallGaussian
import GBLinnikSmallPhysicalParameters
import GBLinnikMinorConjugatePrincipal

open Complex Real
noncomputable section
namespace GBLinnikSmallPhysicalGaussian
open GBLinnikE2SignedGamma (Z)
open GBLinnikMinorConjugate GBLinnikMinorConjugatePrincipal
open GBLinnikSmallPhysicalParameters GBLinnikSmallGaussian GBLinnikSmallScalar GBLinnikSmallRowBound
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs XiZeros
open GBLinnikMajorAnalyticGammaLaplace (K)

theorem principal_small (hGRH : rightNonvanishing) {lam w u U Y : ℝ} (hl : 0<lam)
    (hw : |w|≤U) (hu : 0<u) (hu' : u≤1/250) (hU : U=2*Real.pi/(u*cD^2))
    (hY : 1<Y) (hL : 50≤Real.log Y) (hUY : U≤(2*Real.pi/cD)*√Y) :
    Scale u Y*(√(2*lam/Real.pi)*‖∑' z : NontrivialZero,
      (analyticOrderNatAt riemannZeta z.val:ℂ)*K (Z lam w) z.val‖)<3/4 := by
  have h := actual_principal_bound hGRH hu hu' hU hY hL hUY
  have hb := residue_bound_small hGRH hl hw h.1
  have hC : 0≤Scale u Y := by unfold Scale cD; positivity [Real.log_pos hY]
  exact (mul_le_mul_of_nonneg_left hb hC).trans_lt h.2

lemma Yof_gt_one {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) : 1<Yof N := by
  have h := lower_log hN
  have h0 : 0≤Yof N := by unfold Yof; positivity
  by_contra! hh
  have hL := Real.log_nonpos h0 hh
  linarith

theorem principal_frozen_small (hGRH : rightNonvanishing) {N q : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N) (hq : (q:ℝ) ≤ (23/2500:ℝ)*√(Yof N))
    {lam w : ℝ} (hl : 0<lam) (hw : |w|≤Umax q (Yof N)) :
    Scale (qfrac q (Yof N)) (Yof N)*(√(2*lam/Real.pi)*‖∑' z : NontrivialZero,
      (analyticOrderNatAt riemannZeta z.val:ℂ)*K (Z lam w) z.val‖)<3/4 := by
  have hY := Yof_gt_one hN
  obtain ⟨hu,hu',hU,_,hUY⟩ := uparams hY hq
  exact principal_small hGRH hl hw hu hu' hU hY (lower_log hN) hUY

theorem nonprincipal_frozen_small {N q Q : ℕ} [NeZero q] [NeZero Q]
    (ψ : AddChar (ZMod q) ℂ) (hGRH : rightNonvanishing)
    (hN : (2^13-2)*2^61+4*10^18<N) (hq : q≤Q)
    (hQ : (Q:ℝ) ≤ (23/2500:ℝ)*√(Yof N))
    {lam w : ℝ} (hl : 0<lam) (hw : |w|≤Umax Q (Yof N)) :
    letI := Fintype.ofFinite (PrimitiveNonprincipal q)
    Scale (qfrac Q (Yof N)) (Yof N)*
      (∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖ *
        (√(2*lam/Real.pi)*‖∑' z : zeros χ.val, (analyticOrderNatAt χ.val.LFunction z.val : ℂ) *
          K (Z lam w) z.val‖)) ≤
      (3/4:ℝ)*(∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖) := by
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  have hY := Yof_gt_one hN
  obtain ⟨hu,hu',hU,hK,hUY⟩ := uparams hY hQ
  have hq' : (q:ℝ) ≤ (qfrac Q (Yof N))*cD*√(Yof N) := by rw [← hK]; exact_mod_cast hq
  exact nonprincipal_gaussian_small ψ hGRH hl hw hu hu' hU hY (by norm_num) (lower_log hN) hq'

#print axioms nonprincipal_frozen_small
#print axioms principal_small
#print axioms principal_frozen_small
end GBLinnikSmallPhysicalGaussian
