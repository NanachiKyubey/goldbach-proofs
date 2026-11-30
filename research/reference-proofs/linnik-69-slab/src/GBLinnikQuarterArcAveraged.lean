import GBLinnikQuarterArcScalar
import GBLinnikMajorAnalyticCompactGauss

open Real Finset
namespace GBLinnikQuarterArcAveraged
open GBLinnikQuarterArcScalar GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMajorAnalyticPrimitiveLaplaceBudget
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikWeilDirichletPrime (c)
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikE2SignedGamma (Z)
open XiZeros GBLinnikMajorAnalyticCompactGauss
open scoped BigOperators Classical
noncomputable section

/-- The explicit principal contour remainder after subtracting its actual pole
and ζ-zero contributions, or the actual primitive conductor nonprincipal
remainder after subtracting its zero contribution. -/
def residual {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (Y w : ℝ) : ℂ :=
  if ψ = 1 then
    (∑' n : ℕ, c chi n*Complex.exp (-((n+1:ℕ):ℂ)*Z Y⁻¹ w))
    -K (Z Y⁻¹ w) 1+
    (∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K (Z Y⁻¹ w) r.val)
  else
    letI : NeZero ψ.conductor := ⟨(Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    let χ := ψ.primitiveCharacter
    (∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*Z Y⁻¹ w))+
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K (Z Y⁻¹ w) r.val)

theorem residual_bound (hGRH : rightNonvanishing) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {Y w : ℝ} (hY : 0<Y) (hL : 50≤Real.log Y)
    (hq : (q:ℝ) ≤ cD*√Y) (hw : |w| ≤ Umax q Y) :
    ‖residual ψ Y w‖ ≤ 1.54*√(√Y)*(1+√|w|)*(3.1*Real.log Y) := by
  have hl : 0<Y⁻¹ := by positivity
  have hqN := NeZero.pos q
  have go {B : ℝ} (hB : B ≤ 3.1*Real.log Y) {R : ℂ}
      (hR : ‖R‖ ≤ GBLinnikMajorAnalyticQuarterCert.pref*(Y⁻¹)^(-(1/4:ℝ))*(1+√|w|)*B) :
      ‖R‖ ≤ 1.54*√(√Y)*(1+√|w|)*(3.1*Real.log Y) := by
    rw [scale_cancel hY] at hR
    apply hR.trans
    have hp := mul_le_mul_of_nonneg_right pref_bound (show 0≤√(√Y)*(1+√|w|) by positivity)
    rw [← mul_assoc, ← mul_assoc] at hp
    have hn : 0≤GBLinnikMajorAnalyticQuarterCert.pref*√(√Y)*(1+√|w|) := by
      unfold GBLinnikMajorAnalyticQuarterCert.pref
      positivity
    exact (mul_le_mul_of_nonneg_left hB hn).trans
      (mul_le_mul_of_nonneg_right hp (by linarith))
  by_cases hψ : ψ=1
  · rw [residual, if_pos hψ]
    apply go _ (principal_residual hGRH hl)
    have hh := log_control hY (d:=1) (by norm_num) hqN hq hw
    norm_num at hh
    linarith only [hh,hL]
  · rw [residual, if_neg hψ]
    let d := ψ.conductor
    have hd : 0<d := Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level hqN
    letI : NeZero d := ⟨hd.ne'⟩
    have hχ := (primitiveCharacter_eq_one_iff ψ).not.mpr hψ
    have hr := nonprincipal_residual ψ.primitiveCharacter hχ ψ.primitiveCharacter_isPrimitive hGRH hl (u:=w)
    apply go _ hr
    have hh := log_control hY hd (Nat.le_of_dvd hqN ψ.conductor_dvd_level) hq hw
    linarith only [hh,hL]

/-- Average the vertical residuals with the original modulus-q Gauss
coefficients. The absolute row norm hypothesis is the Parseval/Cauchy–Schwarz
input shared with the zero lane. -/
theorem averaged_vertical (hGRH : rightNonvanishing) {N q : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ) ≤ cD*√(Yof N)) {w : ℝ} (hw : |w| ≤ Umax q (Yof N))
    (G : DirichletCharacter ℂ q → ℂ)
    (hG : (∑ ψ : DirichletCharacter ℂ q, ‖G ψ‖) ≤ (q.totient:ℝ)*√(q:ℝ)) :
    ‖(∑ ψ : DirichletCharacter ℂ q, G ψ*residual ψ (Yof N) w)/(q.totient:ℂ)‖ ≤
      (1/20000:ℝ)*((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  let Y := Yof N
  let S := √(√Y)
  let L := Real.log Y
  let T := 1.54*S*(1+√|w|)*(3.1*L)
  have hY : 0<Y := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hL : 50≤L := lower_log hN
  have hL₀ : 0<L := by linarith
  have hT : 0≤T := by unfold T S; positivity
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : 310000≤S := frozen_quarter_floor hN
  have hsq : S^2=√Y := Real.sq_sqrt (Real.sqrt_nonneg Y)
  have hp : S*√Y=Y^(3/4:ℝ) := by
    unfold S
    rw [Real.sqrt_eq_rpow (√Y), Real.sqrt_eq_rpow Y, ←Real.rpow_mul hY.le, ←Real.rpow_add hY]
    norm_num
  have hsum :
      ‖∑ ψ : DirichletCharacter ℂ q, G ψ*residual ψ Y w‖ ≤ ((q.totient:ℝ)*√(q:ℝ))*T := by
    calc
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖G ψ*residual ψ Y w‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖G ψ‖*T := by
        apply sum_le_sum
        intro ψ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (residual_bound hGRH ψ hY hL hq hw) (norm_nonneg _)
      _ ≤ ((q.totient:ℝ)*√(q:ℝ))*T := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hG hT
  have hh : √(q:ℝ)*T ≤ (1/20000:ℝ)*(Y^(3/4:ℝ)*L) := by
    have hshape : √(q:ℝ)*(1+√|w|) ≤ 3.18*S := shape_bound hY hq hw
    have hc := mul_le_mul_of_nonneg_right hshape (show 0≤1.54*S*(3.1*L) by positivity)
    calc
      √(q:ℝ)*T = (√(q:ℝ)*(1+√|w|))*(1.54*S*(3.1*L)) := by unfold T; ring
      _ ≤ (3.18*S)*(1.54*S*(3.1*L)) := hc
      _ = (3.18*1.54*3.1)*(√Y*L) := by
        rw [show √Y=S^2 from hsq.symm]
        ring
      _ ≤ (S/20000)*(√Y*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [←hp]; ring
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hφ).mpr
  exact hsum.trans (calc
    _ = (q.totient:ℝ)*(√(q:ℝ)*T) := by ring
    _ ≤ (q.totient:ℝ)*((1/20000:ℝ)*(Y^(3/4:ℝ)*L)) :=
      mul_le_mul_of_nonneg_left hh hφ.le
    _ = _ := by ring)

#print axioms residual_bound
#print axioms averaged_vertical
end
end GBLinnikQuarterArcAveraged
