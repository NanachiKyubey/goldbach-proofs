import GBLinnikMinorRationalScalars
import GBLinnikMinorRationalEndpoints

open Real
namespace GBLinnikMinorRationalCaps
open GBLinnikMGlobPointwise GBLinnikSmallPhysicalParameters
noncomputable section

def analyticAmp (N : ℕ) (Q D : ℝ) : ℝ :=
  2.081*((0.758051+largeCoef N+shoulderCoef N)*scale N) +
  (max (7*(N:ℝ)/(2*Q)) ((N:ℝ)/(2*π*D*(D^2-1))) +
  (14*Qglob N/π)*2.081 +
  (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2)) + 2*√(N:ℝ)

theorem analytic_amp_row {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {r : Row} (hr : r.good) (hlo : r.lo≤N) (hhi : N≤r.hi) :
    analyticAmp N r.q r.D ≤ (r.amp:ℝ)*((N:ℝ)^(3/4:ℝ)*Real.log N) := by
  let X := (N:ℝ)^(1/4:ℝ)
  let L := Real.log N
  let T := X^3*L
  let q : ℝ := r.q
  let D : ℝ := r.D
  let l : ℝ := r.logLo
  let x : ℝ := r.rootLo
  let y : ℝ := r.rootHi
  have hn := N_pos_real hN
  have hX : 0<X := by unfold X; positivity
  have h4 : X^4=(N:ℝ) := by unfold X; rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]; norm_num
  have h3 : X^3=(N:ℝ)^(3/4:ℝ) := by unfold X; rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]; norm_num
  have h2 : X^2=√(N:ℝ) := by unfold X; rw [←Real.rpow_natCast,←Real.rpow_mul hn.le, Real.sqrt_eq_rpow]; norm_num
  have hsc := scale_bound hN hmax
  rw [←h3] at hsc
  have hsc0 : 0≤scale N := by
    have hy := physical_positive hN
    have hl := lower_log hN
    unfold scale; exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨hxX,hXy⟩ := root_bounds hr hlo hhi
  have hlL := (log_bounds hr hlo hhi).1
  obtain ⟨_,_,hq,hD,_,_,hx,_,_,hl,_,_,ha,_⟩ := hr
  have hl₀ : 0<l := by unfold l; exact_mod_cast hl
  have hx₀ : 0<x := by unfold x; exact_mod_cast hx
  have hq₀ : 0<q := by unfold q; exact_mod_cast hq
  have hD' : 16≤D := by unfold D; exact_mod_cast hD
  have hD₀ : 0<D := by linarith
  have hD₂ : 0<D^2-1 := by
    have h := mul_le_mul hD' hD' (by norm_num : (0:ℝ)≤16) hD₀.le
    nlinarith only [h]
  have hL : 0<L := hl₀.trans_le hlL
  have hT : 0<T := by unfold T; positivity
  have hsmooth : 2.081*((0.758051+largeCoef N+shoulderCoef N)*scale N)
      ≤ (smoothCap:ℝ)*T := by
    have h1 : 0.758051+largeCoef N+shoulderCoef N ≤ (0.758051+0.00572+0.0000002:ℝ) :=
      by linarith only [largeCoef_bound hN,shoulderCoef_bound hN]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hsc hsc0 (by norm_num)) (by norm_num : (0:ℝ)≤2.081)
    unfold smoothCap T
    push_cast
    convert h using 1 <;> ring
  have hpoleQ : 7*(N:ℝ)/(2*q) ≤ (7*y/(2*q*l))*T := by
    have h : 7*X/(2*q*L) ≤ 7*y/(2*q*l) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXy (by norm_num))
        (by positivity)
      exact mul_le_mul_of_nonneg_left hlL (by positivity)
    apply (mul_le_mul_of_nonneg_right h hT.le).trans_eq' ?_
    unfold T
    rw [← h4]
    field_simp
  have hpoleD : (N:ℝ)/(2*π*D*(D^2-1)) ≤ (y/(6.28*D*(D^2-1)*l))*T := by
    have hb : (6.28:ℝ)≤2*π := by linarith [Real.pi_gt_d2]
    have h : X/(2*π*D*(D^2-1)*L) ≤ y/(6.28*D*(D^2-1)*l) := by
      apply div_le_div₀ (hX.le.trans hXy) hXy (by positivity)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hb hD₀.le) le_rfl hD₂.le (by positivity))
        hlL hl₀.le (by positivity)
    apply (mul_le_mul_of_nonneg_right h hT.le).trans_eq' ?_
    unfold T
    rw [←h4]
    field_simp
  have hpole : max (7*(N:ℝ)/(2*q)) ((N:ℝ)/(2*π*D*(D^2-1))) ≤
      (max (7*y/(2*q*l)) (y/(6.28*D*(D^2-1)*l)))*T := by
    apply max_le
    · exact hpoleQ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
    · exact hpoleD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le)
  have hOff : (14*Qglob N/π)*2.081 ≤ (350*2.081/(3.14*x^2*l))*T := by
    have h : (350*2.081:ℝ)/(π*X^2*L) ≤ (350*2.081)/(3.14*x^2*l) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul (mul_le_mul Real.pi_gt_d2.le (pow_le_pow_left₀ hx₀.le hxX 2)
        (by positivity) Real.pi_pos.le) hlL hl₀.le (by positivity)
    apply (mul_le_mul_of_nonneg_right h hT.le).trans_eq' ?_
    unfold T Qglob
    change (350*2.081)/(π*X^2*L)*(X^3*L) = 14*(25*X)/π*2.081
    field_simp
    <;> ring
  have hTail : (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) ≤
      (100000000/(x^3*l))*T := by
    have h : (100000000:ℝ)/T ≤ 100000000/(x^3*l) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hx₀.le hxX 3) hlL hl₀.le (by positivity)
    exact (tail_absolute hN).trans ((by field_simp [hT.ne'] : (100000000:ℝ)=100000000/T*T).le.trans
      (mul_le_mul_of_nonneg_right h hT.le))
  have hPP : 2*√(N:ℝ) ≤ (2/(x*l))*T := by
    have h : (2:ℝ)/(X*L) ≤ 2/(x*l) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul hxX hlL hl₀.le hX.le
    apply (mul_le_mul_of_nonneg_right h hT.le).trans_eq' ?_
    unfold T
    rw [←h2]
    field_simp
  have hR : ((r.ampBound:ℚ):ℝ) ≤ (r.amp:ℝ) := by exact_mod_cast ha
  have hEq : ((r.ampBound:ℚ):ℝ) = (smoothCap:ℝ) +
      max (7*y/(2*q*l)) (y/(6.28*D*(D^2-1)*l)) +
      350*2.081/(3.14*x^2*l) + 100000000/(x^3*l) + 2/(x*l) := by
    unfold Row.ampBound x y q D l
    push_cast [Rat.cast_max]
    norm_num
  rw [hEq] at hR
  unfold analyticAmp
  rw [←h3]
  change _ ≤ (r.amp:ℝ)*T
  nlinarith only [hsmooth,hpole,hOff,hTail,hPP,mul_le_mul_of_nonneg_right hR hT.le]

#print axioms analytic_amp_row
end
end GBLinnikMinorRationalCaps
