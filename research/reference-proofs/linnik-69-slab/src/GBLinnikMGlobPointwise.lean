import LinnikTotientBound
import GBLinnikQuarterArcScalar

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section

def Qglob (N : ℕ) : ℝ := 25 * (N:ℝ)^(1/4:ℝ)
def QD (Y : ℝ) : ℝ := cD * √Y
def poleArg (Y β : ℝ) : ℂ := 1-((2*π*Y*β:ℝ):ℂ)*Complex.I
def pole (q : ℕ) (Y β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)) * ((Y:ℂ)/poleArg Y β)

lemma poleArg_real_le (Y β : ℝ) : 1 ≤ ‖poleArg Y β‖ := by
  simpa [poleArg, Complex.mul_re, Complex.sub_re, Complex.mul_im] using
    (Complex.abs_re_le_norm (poleArg Y β))

lemma poleArg_imag_le {Y β : ℝ} (hY : 0≤Y) : 2*π*Y*|β| ≤ ‖poleArg Y β‖ := by
  have h := Complex.abs_im_le_norm (poleArg Y β)
  have hi : (poleArg Y β).im = -(2*π*Y*β) := by
    simp [poleArg,Complex.mul_im,Complex.sub_im]
  rw [hi,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤2*π*Y)] at h
  exact h

lemma norm_pole_le {q : ℕ} [NeZero q] {Y β : ℝ} (hY : 0≤Y) :
    ‖pole q Y β‖ ≤ (1/(q.totient:ℝ))*(Y/‖poleArg Y β‖) := by
  have hμ : |(ArithmeticFunction.moebius q:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  unfold pole
  rw [norm_mul,norm_div,norm_div,Complex.norm_intCast,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hY]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ (by positivity)) (by positivity)

lemma large_q_raw {q : ℕ} [NeZero q] {Y β Q R : ℝ} (hY : 0≤Y) (hQ : 0<Q)
    (hq : Q≤q) (hR : (q:ℝ)/(q.totient:ℝ)≤R) :
    ‖pole q Y β‖ ≤ R * (Y/Q) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h1 := poleArg_real_le Y β
  calc
    _ ≤ (1/(q.totient:ℝ))*(Y/‖poleArg Y β‖) := norm_pole_le hY
    _ ≤ (1/(q.totient:ℝ))*(Y/1) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY (by norm_num) h1) (by positivity)
    _ = ((q:ℝ)/(q.totient:ℝ))*(Y/q) := by field_simp
    _ ≤ ((q:ℝ)/(q.totient:ℝ))*(Y/Q) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY hQ hq) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)

lemma shoulder_raw {q : ℕ} [NeZero q] {Y β D R : ℝ} (hY : 0<Y) (hD : 0<D)
    (hβ : 1/((q:ℝ)*D) ≤ |β|) (hR : (q:ℝ)/(q.totient:ℝ)≤R) :
    ‖pole q Y β‖ ≤ R * (D/(2*π)) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hA := (mul_le_mul_of_nonneg_left hβ (show 0≤2*π*Y by positivity)).trans
    (poleArg_imag_le (β:=β) hY.le)
  calc
    _ ≤ (1/(q.totient:ℝ))*(Y/‖poleArg Y β‖) := norm_pole_le hY.le
    _ ≤ (1/(q.totient:ℝ))*(Y/(2*π*Y*(1/((q:ℝ)*D)))) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY.le (by positivity) hA) (by positivity)
    _ = ((q:ℝ)/(q.totient:ℝ))*(D/(2*π)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)

lemma Qglob_scale {N : ℕ} (hY : 0<Yof N) :
    Qglob N = 25*(6/5:ℝ)^(1/4:ℝ)*(Yof N)^(1/4:ℝ) := by
  have hN : (N:ℝ)=(6/5:ℝ)*Yof N := by unfold Yof; ring
  unfold Qglob
  conv_lhs => rw [hN]
  rw [Real.mul_rpow (by norm_num) hY.le]
  ring

/-- Case 4: extra principal pole on the large-q Dirichlet arc.
Exact script scaling (6/5)^(-1/4) / (25 log Y). -/
theorem large_q_normalized {N q : ℕ} [NeZero q] {β : ℝ}
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : Qglob N ≤ q) (hcap : q ≤ 2^74) :
    ‖pole q (Yof N) β‖ ≤ ((299/40:ℝ)/(25*(6/5:ℝ)^(1/4:ℝ)*Real.log (Yof N))) *
      ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  let Y := Yof N
  have hY : 0<Y := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hL : 0<Real.log Y := lt_of_lt_of_le (by norm_num) (lower_log hN)
  have hQeq := Qglob_scale hY
  have hQ : 0 < Qglob N := by rw [hQeq]; positivity
  have hr := large_q_raw (β:=β) hY.le hQ hq
    (LinnikTotientBound.ratio_le_299_over_40 (NeZero.pos q) hcap)
  apply hr.trans_eq
  rw [hQeq]
  change (299/40:ℝ)*(Y/(25*(6/5:ℝ)^(1/4:ℝ)*Y^(1/4:ℝ))) =
    (299/40:ℝ)/(25*(6/5:ℝ)^(1/4:ℝ)*Real.log Y)*(Y^(3/4:ℝ)*Real.log Y)
  have hE : Y^(3/4:ℝ)*Y^(1/4:ℝ)=Y := by
    rw [←Real.rpow_add hY]; norm_num
  field_simp [hL.ne', (show 0 < (6/5:ℝ)^(1/4:ℝ) by positivity).ne',
    (show 0 < Y^(1/4:ℝ) by positivity).ne']
  nlinarith only [hE]

/-- Case 5: shoulder lies outside the Dirichlet cutoff 1/(q QD).
Its global pole is still present out to 1/(4q Qglob), but only the
inner inequality is needed to bound its size. -/
theorem shoulder_normalized {N q : ℕ} [NeZero q] {β : ℝ}
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hβ : 1/((q:ℝ)*QD (Yof N)) ≤ |β|) (hcap : q ≤ 2^50) :
    ‖pole q (Yof N) β‖ ≤
      ((7:ℝ)*cD/(2*π*(Yof N)^(1/4:ℝ)*Real.log (Yof N))) *
      ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  let Y := Yof N
  have hY : 0<Y := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hL : 0<Real.log Y := lt_of_lt_of_le (by norm_num) (lower_log hN)
  have hD : 0<QD Y := by unfold QD cD; positivity
  have hr := shoulder_raw hY hD hβ (LinnikTotientBound.ratio_le_seven (NeZero.pos q) hcap)
  apply hr.trans_eq
  unfold QD
  change (7:ℝ)*(cD*√Y/(2*π)) =
    (7:ℝ)*cD/(2*π*Y^(1/4:ℝ)*Real.log Y)*(Y^(3/4:ℝ)*Real.log Y)
  have hE : √Y * Y^(1/4:ℝ)=Y^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hY]; norm_num
  field_simp [hL.ne', Real.pi_ne_zero,
    (show 0 < Y^(1/4:ℝ) by positivity).ne']
  rw [mul_assoc cD,hE]

#print axioms large_q_normalized
#print axioms shoulder_normalized
end
end GBLinnikMGlobPointwise
