import GBLinnikMinorSpectralDecomposition
import GBLinnikWeilCentralActualComplete
import GBLinnikMinorInducedBound
import GBLinnikCentralPrincipalGauss
import GBLinnikMGlobSelection

open Real Finset
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace GBLinnikMinorLocalLaplace
open GBLinnikSmallScalar GBLinnikSmallPhysicalParameters GBLinnikSmallPhysicalCombined
open GBLinnikMajorAnalyticCompactGauss
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z Z_re)
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMinorSpectralDecomposition
open GBLinnikMinorGaussTotal

def addPhase (q a : ℕ) [NeZero q] : AddChar (ZMod q) ℂ :=
  ZMod.stdAddChar.mulShift (a : ZMod q)

def scaleY (Y : ℝ) : ℝ := Y^(3/4:ℝ)*log Y

def localLaplace {q : ℕ} [NeZero q] (a : ℕ) (Y w : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n:ℂ)*Complex.exp (-(Z Y⁻¹ w*(n:ℂ))) *
    addPhase q a (n:ZMod q)

def localPole {q : ℕ} [NeZero q] (a : ℕ) (Y w : ℝ) : ℂ :=
  (gauss (phase q a) (1 : DirichletCharacter ℂ q)/(q.totient:ℂ))*K (Z Y⁻¹ w) 1

theorem gauss_phase {q a : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    gaussSum χ⁻¹ (addPhase q a) = gauss (phase q a) χ := by
  rw [GBLinnikMinorGaussNorm.gaussSum_inv_eq_unit]
  congr 1
  funext u
  rw [GBLinnikMajorAnalyticCompactParseval.packet_phase]
  rfl

theorem physical_fraction {q : ℕ} [NeZero q] {Y : ℝ} (hY : 0 < Y)
    (hq : (q:ℝ) ≤ cD*√Y) :
    let u := qfrac q Y
    0 < u ∧ u ≤ 1 ∧ (q:ℝ)=u*cD*√Y ∧ Umax q Y = 2*π/(u*cD^2) := by
  intro u
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hC : 0 < cD := by norm_num [cD]
  have hS := Real.sqrt_pos.2 hY
  have hD := mul_pos hC hS
  refine ⟨div_pos hq₀ hD,(div_le_one hD).2 hq,?_,?_⟩
  · unfold u qfrac
    field_simp
  · unfold Umax u qfrac
    field_simp

theorem gamma_bound (hGRH : rightNonvanishing) {N q a : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ) ≤ cD*√(Yof N)) (ha : a.Coprime q)
    {w : ℝ} (hw : |w| ≤ Umax q (Yof N)) :
    ‖(∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ (addPhase q a) * residueAll χ (Yof N)⁻¹ w)/(q.totient:ℂ)‖
      ≤ (0.75800001:ℝ)*scaleY (Yof N) := by
  letI := Fintype.ofFinite (Nonprincipal q)
  let Y := Yof N
  have hY₂ := GBLinnikCentralPrincipalGamma.physical_threshold hN
  have hY : 1 < Y := (by norm_num : (1:ℝ)<10^22).trans_le hY₂
  have hs : 0 ≤ scaleY Y := mul_nonneg (Real.rpow_nonneg (by linarith) _) (log_pos hY).le
  by_cases hsm : (q:ℝ) ≤ (23/2500:ℝ)*√Y
  · exact (actual_small_all (addPhase q a) hGRH hN hsm hw).trans
      (by simpa only [scaleY,mul_assoc] using
        mul_le_mul_of_nonneg_right (by norm_num : (3/4:ℝ)≤0.75800001) hs)
  have hf := physical_fraction (q:=q) (show 0 < Y by linarith) hq
  dsimp only at hf
  let u := qfrac q Y
  have hw' : |w| ≤ 2*π/(u*cD^2) := hw.trans_eq hf.2.2.2
  have hn := GBLinnikWeilCentralActualComplete.residue_bound hN (addPhase q a) hGRH hY
    hf.1 hf.2.1 hf.2.2.1.le hw'
  have hp := GBLinnikCentralPrincipalGamma.principal_gauss_budget hGRH hN
    (le_of_not_ge hsm) ha hw
  have he : principalResidue Y⁻¹ w = zetaResidue (Z Y⁻¹ w) := rfl
  have hp' : ‖(gaussSum (1 : DirichletCharacter ℂ q) (addPhase q a)/(q.totient:ℂ))*principalResidue Y⁻¹ w‖
      ≤ (0.00000001:ℝ)*scaleY Y := by
    rw [show gaussSum (1 : DirichletCharacter ℂ q) (addPhase q a) =
      gauss (phase q a) (1 : DirichletCharacter ℂ q) by
        simpa only [inv_one] using (gauss_phase (q:=q) (a:=a) (1:DirichletCharacter ℂ q)),he]
    change _ ≤ (0.00000001:ℝ)*((Yof N)^(3/4:ℝ)*log (Yof N))
    exact hp.trans (by norm_num)
  rw [sum_all_eq_split,add_div]
  calc
    _ ≤ ‖(gaussSum (1 : DirichletCharacter ℂ q) (addPhase q a) *
          principalResidue (Yof N)⁻¹ w)/(q.totient:ℂ)‖ +
        ‖(∑ χ : Nonprincipal q, gaussSum χ.val⁻¹ (addPhase q a) *
          nonprincipalResidue χ (Yof N)⁻¹ w)/(q.totient:ℂ)‖ := norm_add_le _ _
    _ ≤ (0.00000001:ℝ)*scaleY Y+0.758*scaleY Y := by
      apply add_le_add
      · simpa only [div_mul_eq_mul_div] using hp'
      · simpa only [scaleY,mul_assoc] using hn
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem local_error (hGRH : rightNonvanishing) {N q a : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ) ≤ cD*√(Yof N)) (ha : a.Coprime q)
    {w : ℝ} (hw : |w| ≤ Umax q (Yof N)) :
    ‖localLaplace (q:=q) a (Yof N) w - localPole (q:=q) a (Yof N) w‖ ≤
        (0.758051:ℝ)*scaleY (Yof N) := by
  let Y := Yof N
  let z := Z Y⁻¹ w
  let S := localLaplace (q:=q) a Y w
  let P := localPole (q:=q) a Y w
  let A (χ : DirichletCharacter ℂ q) := gaussSum χ⁻¹ (addPhase q a)
  let L := (∑ χ, A χ * primitiveFull χ z)/(q.totient:ℂ)
  let V := (∑ χ, A χ * GBLinnikQuarterArcAveraged.residual χ Y w)/(q.totient:ℂ)
  let R := (∑ χ, A χ * residueAll χ Y⁻¹ w)/(q.totient:ℂ)
  have hY₂ := GBLinnikCentralPrincipalGamma.physical_threshold hN
  have hY : 0 < Y := (by norm_num : (0:ℝ)<10^22).trans_le hY₂
  have hs : 0 ≤ scaleY Y := mul_nonneg (Real.rpow_nonneg hY.le _) (log_pos (show 1<Y by linarith)).le
  have haOne : gaussSum (1 : DirichletCharacter ℂ q) (addPhase q a) =
      gauss (phase q a) (1 : DirichletCharacter ℂ q) := by
    simpa only [inv_one] using (gauss_phase (q:=q) (a:=a) (1:DirichletCharacter ℂ q))
  have he : L = P+V-R := by
    have h := normalized_decomposition (addPhase q a) (w:=w) hY
    simpa only [L,V,R,P,A,z,localPole,inv_one,gauss_phase,haOne] using h
  have hL : ‖S-L‖ ≤ (1/10^13:ℝ)*scaleY Y := by
    unfold S L localLaplace primitiveFull scaleY
    simpa only [A,mul_assoc] using GBLinnikMinorInducedPointwise.laplace_spectral_error hY₂
      (by simpa only [cD] using hq) (addPhase q a) (Z_re _ _)
  have hV : ‖V‖ ≤ (1/20000:ℝ)*scaleY Y := by
    unfold V A scaleY
    simp only [gauss_phase]
    exact GBLinnikQuarterArcAveraged.actual_averaged_vertical hGRH hN hq hw a
  have hR : ‖R‖ ≤ 0.75800001*scaleY Y := gamma_bound hGRH hN hq ha hw
  change ‖S-P‖ ≤ _
  have hE : S-P = (S-L) + (V-R) := by rw [he]; ring
  rw [hE]
  have h := (norm_add_le (S-L) (V-R)).trans
    (add_le_add hL ((norm_sub_le V R).trans (add_le_add hV hR)))
  refine h.trans ?_
  nlinarith only [hs]

#print axioms local_error
end GBLinnikMinorLocalLaplace
