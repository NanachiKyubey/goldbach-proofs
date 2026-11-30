import Mathlib
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit

section

namespace MertensCountedBand

def subLogMilli : ℕ → ℕ
  | 0 => 118 | 1 => 224 | 2 => 319 | 3 => 406
  | 4 => 486 | 5 => 560 | 6 => 629 | _ => 694

def gridQ (n : ℕ) : ℚ := (2:ℚ)^(n/8)*(8+(Nat.mod n 8 : ℕ))/8
def upperQ (n : ℕ) : ℚ := (2:ℚ)^(n/8)*(9+(Nat.mod n 8 : ℕ))/8
def logCapQ (n : ℕ) : ℚ :=
  (693148/1000000:ℚ)*(n/8 : ℕ) + (subLogMilli (Nat.mod n 8):ℚ)/1000
def denQ (n : ℕ) : ℚ := 10*(logCapQ n + 2/upperQ n)
def bandK (n : ℕ) : ℕ := ⌊(2200:ℚ)/(693148/1000000 * denQ n)⌋₊
def residualQ (n : ℕ) : ℚ := 2200/denQ n - (693148/1000000:ℚ)*bandK n
def offWeightQ (n : ℕ) : ℚ := 1 / ((2:ℚ)^(bandK n)*(1+residualQ n/4)^4)
def onWeightQ : ℚ := 1/(2:ℚ)^1000
def countCapQ (n : ℕ) : ℚ :=
  (((upperQ n-gridQ n)*max 0 (logCapQ n-18/10))/(314/100)+8/10*logCapQ n+20)/(gridQ n)^2
def bandWeightQ (n : ℕ) : ℚ := countCapQ n*(offWeightQ n+onWeightQ)/2

noncomputable def grid (n : ℕ) : ℝ := gridQ n
noncomputable def upper (n : ℕ) : ℝ := upperQ n
noncomputable def logCap (n : ℕ) : ℝ := logCapQ n
noncomputable def den (n : ℕ) : ℝ := denQ n
noncomputable def offWeight (n : ℕ) : ℝ := offWeightQ n
noncomputable def onWeight : ℝ := onWeightQ
noncomputable def countCap (n : ℕ) : ℝ := countCapQ n
noncomputable def bandWeight (n : ℕ) : ℝ := bandWeightQ n

theorem grid_eq (n : ℕ) : grid n = (2:ℝ)^(n/8)*(8+(Nat.mod n 8 : ℕ))/8 := by
  simp [grid,gridQ]
theorem upper_eq (n : ℕ) : upper n = (2:ℝ)^(n/8)*(9+(Nat.mod n 8 : ℕ))/8 := by
  simp [upper,upperQ]
theorem logCap_eq (n : ℕ) : logCap n = 0.693148*(n/8 : ℕ)+(subLogMilli (Nat.mod n 8):ℝ)/1000 := by
  simp [logCap,logCapQ] <;> norm_num
theorem den_eq (n : ℕ) : den n = 10*(logCap n+2/upper n) := by
  simp [den,denQ,logCap,upper]
theorem offWeight_eq (n : ℕ) : offWeight n =
    1/((2:ℝ)^(bandK n)*(1+(2200/den n-0.693148*(bandK n:ℝ))/4)^4) := by
  simp [offWeight,offWeightQ,residualQ,den]; norm_num
theorem onWeight_eq : onWeight = 1/(2:ℝ)^1000 := by simp [onWeight,onWeightQ]
theorem countCap_eq (n : ℕ) : countCap n =
    (((upper n-grid n)*max 0 (logCap n-1.8))/3.14+0.8*logCap n+20)/(grid n)^2 := by
  simp [countCap,countCapQ,upper,grid,logCap]; norm_num
theorem bandWeight_eq (n : ℕ) : bandWeight n = countCap n*(offWeight n+onWeight)/2 := by
  simp [bandWeight,bandWeightQ,countCap,offWeight,onWeight]

end MertensCountedBand
end

section

namespace MertensOffsetBand
open MertensCountedBand

def bandDenQ (n : ℕ) : ℚ := max 2 ((97/10)*(logCapQ n-143/100))

/-- For an ordinate-dependent zero-free denominator d and a log x threshold K,
round K/d down to a power of two and use a fourth-power bound on the residual. -/
def bits (K : ℕ) (d : ℚ) : ℕ := ⌊(K:ℚ)/(693148/1000000*d)⌋₊
def residual (K : ℕ) (d : ℚ) : ℚ := K/d-(693148/1000000:ℚ)*bits K d
def decayQ (K : ℕ) (d : ℚ) : ℚ := 1/((2:ℚ)^(bits K d)*(1+residual K d/4)^4)
def weightQ (K : ℕ) (n : ℕ) : ℚ := countCapQ n*(decayQ K (bandDenQ n)+onWeightQ)/2

noncomputable def bandDen (n : ℕ) : ℝ := bandDenQ n
noncomputable def off (K : ℕ) (n : ℕ) : ℝ := decayQ K (bandDenQ n)
noncomputable def weight (K : ℕ) (n : ℕ) : ℝ := weightQ K n

theorem bandDen_eq (n : ℕ) : bandDen n = max 2 (9.7*(logCap n-1.43)) := by
  simp [bandDen,bandDenQ,logCap]; norm_num

theorem weight_eq (K n : ℕ) : weight K n = countCap n*(off K n+onWeight)/2 := by
  simp [weight,weightQ,countCap,off,onWeight]

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉ : ℤ)/(10^25 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_mass :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1944 n)) ≤ (24/10^13 : ℚ) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_slope :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1944 n * min (upperQ n) (20000000/27))) ≤
      (1549/10^9 : ℚ) := by
  decide +kernel

theorem mass_sum : (∑ n ∈ Finset.Ico 16 800, weight 1944 n) ≤ (2.4e-12 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1944 n))).trans rounded_mass
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1944 n:ℝ)) ≤ _
  convert hr using 1 <;> norm_num

theorem slope_sum :
    (∑ n ∈ Finset.Ico 16 800, weight 1944 n * min (upper n) (2/2.7e-6)) ≤ (1.549e-6 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1944 n * min (upperQ n) (20000000/27)))).trans rounded_slope
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1944 n:ℝ)*min (upperQ n:ℝ) (2/2.7e-6)) ≤ _
  convert hr using 1 <;> norm_num

end MertensOffsetBand

end

section

namespace MertensE064
open MertensCountedBand MertensOffsetBand

noncomputable abbrev halfWidth : ℝ := 2.5e-6
abbrev leftShift : ℝ := 0
def halfWidthQ : ℚ := 1/400000

def NewRegion : Prop := ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
  22500 ≤ |z.im| → z.re ≤ 1-1/(9.76*(Real.log |z.im|-2.65))

def denQ (n : ℕ) : ℚ := if 22500 ≤ gridQ n then
    max 2 ((976/100)*(logCapQ n-265/100)) else MertensOffsetBand.bandDenQ n

def pairedQ (n : ℕ) : ℚ := countCapQ n*(decayQ 1499 (denQ n)+onWeightQ)/2
noncomputable def weight (n : ℕ) : ℝ := pairedQ n
noncomputable def offWeight (n : ℕ) : ℝ := decayQ 1499 (denQ n)
theorem weight_eq (n : ℕ) : weight n = countCap n*(offWeight n+onWeight)/2 := by
  simp [weight,pairedQ,countCap,offWeight,onWeight]

/-- In ten bands the box transform is close to a sine zero. The second
entry is an upper bound for distance to k*pi in units of 0.001. -/
def phaseRow : ℕ → ℕ × ℕ
  | 158 => (1,850) | 159 => (1,686) | 160 => (1,522) | 161 => (1,194)
  | 162 => (1,465) | 163 => (1,793) | 169 => (2,388) | 170 => (2,929)
  | 173 => (3,909) | 174 => (3,411) | _ => (0,1001)

def phase (n : ℕ) := (phaseRow n).1
def radiusQ (n : ℕ) : ℚ := ((phaseRow n).2:ℚ)/1000
noncomputable def radius (n : ℕ) : ℝ := radiusQ n

def numeratorQ (n : ℕ) : ℚ := if phase n = 0 then (1000001/1000000 : ℚ)^2
  else 4*halfWidthQ^2+(radiusQ n)^2
noncomputable def numerator (n : ℕ) : ℝ := numeratorQ n
theorem numerator_eq (n : ℕ) : numerator n = if phase n = 0 then (1.000001:ℝ)^2
    else 4*halfWidth^2+(radius n)^2 := by
  by_cases h : phase n=0 <;> simp [numerator,numeratorQ,halfWidthQ,halfWidth,radius,h] <;> norm_num

private def phaseBounds (n : ℕ) : Prop := phase n ≠ 0 →
  halfWidthQ * upperQ n - (phase n:ℚ)*(314/100) ≤ radiusQ n ∧
  (phase n:ℚ)*(22/7) - halfWidthQ * gridQ n ≤ radiusQ n

private instance (n : ℕ) : Decidable (phaseBounds n) := by unfold phaseBounds; infer_instance
set_option maxRecDepth 30000 in
private theorem checkedPhases : ∀ n : Fin 800, phaseBounds n.val := by decide +kernel

theorem phase_radii {n : ℕ} (hn : n < 800) (hk : phase n ≠ 0) :
    halfWidth*upper n-(phase n:ℝ)*3.14 ≤ radius n ∧
    (phase n:ℝ)*(22/7)-halfWidth*grid n ≤ radius n := by
  obtain ⟨hA,hB⟩ := checkedPhases ⟨n,hn⟩ hk
  have a := (Rat.cast_le (K:=ℝ)).mpr hA
  have b := (Rat.cast_le (K:=ℝ)).mpr hB
  push_cast [halfWidthQ] at a b
  dsimp only [upper,grid,radius,halfWidth]
  constructor <;> linarith only [a,b]

def multiplierQ (n : ℕ) : ℚ :=
  min (upperQ n+1) ((gridQ n+1)*numeratorQ n/(halfWidthQ*gridQ n)^2)+1/1499+(41/10)/gridQ n
noncomputable def multiplier (n : ℕ) : ℝ := multiplierQ n
theorem multiplier_eq (n : ℕ) : multiplier n =
    min (upper n+1) ((grid n+1)*numerator n/(halfWidth*grid n)^2)+1/1499+4.1/grid n := by
  simp [multiplier,multiplierQ,grid,upper,numerator,halfWidthQ,halfWidth]; norm_num

noncomputable def boxFactor (t : ℝ) : ℝ :=
  min 1 (min ((1.000001:ℝ)^2) (4*halfWidth^2+(Real.sin (halfWidth*t))^2)/(halfWidth*t)^2)
noncomputable def profile (t : ℝ) : ℝ := (t+1)*boxFactor t + 1/1499 + 4.1/t

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉:ℤ)/(10^25:ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem exact_sum :
    (∑ n ∈ Finset.Ico 16 800, rounded (pairedQ n*multiplierQ n)) ≤ (1217/10^9:ℚ) := by
  decide +kernel

/-- Verified combined coefficient for the one-step loss from log x=1500. -/
theorem weight_sum :
    (∑ n ∈ Finset.Ico 16 800, weight n*multiplier n) ≤ (1.217e-6:ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (pairedQ n*multiplierQ n))).trans exact_sum
  have hc := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hc
  change (∑ n ∈ Finset.Ico 16 800, (pairedQ n:ℝ)*(multiplierQ n:ℝ)) ≤ _
  convert hc using 1 <;> norm_num

end MertensE064

end

section

namespace MertensBox
open Real MeasureTheory Set

noncomputable def box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  (2*h)⁻¹ • ∫ v in (u-h)..(u+h), f v

noncomputable def boxes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | k+1 => box h (boxes h f k)

/-- A centered box average preserves any uniform bound over its support. -/
theorem box_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h C u : ℝ} (hh : 0 < h) (f : ℝ → E)
    (hf : ∀ v ∈ Icc (u-h) (u+h), ‖f v‖ ≤ C) : ‖box h f u‖ ≤ C := by
  have hle : u-h ≤ u+h := by linarith
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=u-h) (b:=u+h)
    (fun v hv => hf v (by rw [uIoc_of_le hle] at hv; exact ⟨hv.1.le,hv.2⟩))
  rw [show u+h-(u-h) = 2*h by ring,abs_of_pos (by positivity)] at hi
  rw [box,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc _ ≤ (2*h)⁻¹*(C*(2*h)) := mul_le_mul_of_nonneg_left hi (by positivity)
       _ = _ := by field_simp

theorem boxes_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h C : ℝ} (hh : 0 < h) (f : ℝ → E) (k : ℕ) (u : ℝ)
    (hf : ∀ v ∈ Icc (u-k*h) (u+k*h), ‖f v‖ ≤ C) : ‖boxes h f k u‖ ≤ C := by
  induction k generalizing u with
  | zero => simpa [boxes] using hf u (by simp)
  | succ k ih =>
    apply box_bound hh
    intro v hv
    apply ih
    intro w hw
    apply hf
    simp only [Nat.cast_add_one] at *
    constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2]

private theorem box_exp {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) (u : ℝ) :
    box h (fun v : ℝ => Complex.exp (z*(v:ℂ))) u =
      (Complex.sinh (z*(h:ℂ))/(z*(h:ℂ)))*Complex.exp (z*(u:ℂ)) := by
  let f := fun v : ℝ => Complex.exp (z*(v:ℂ))
  have hd (v : ℝ) : HasDerivAt (fun t => f t/z) (f v) v := by
    have he := ((((hasDerivAt_id v).ofReal_comp).const_mul z).cexp.div_const z)
    convert he using 1 <;> first | rfl | (dsimp [f]; field_simp <;> ring)
  have hi : IntervalIntegrable f volume (u-h) (u+h) := by
    exact (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable ..
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi
  change (2*h)⁻¹ • (∫ v in (u-h)..(u+h), f v) = _
  rw [hI,Complex.real_smul]
  dsimp only [f]
  push_cast
  rw [mul_add z,mul_sub z,Complex.exp_add,Complex.exp_sub,Complex.sinh,Complex.exp_neg]
  have hh' : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hz,hh',Complex.exp_ne_zero]
  <;> ring

/-- The transform of the k-fold centered box is the k-th power of the
one-box transform, also at complex frequencies from zeros off the line. -/
theorem boxes_exp {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) (k : ℕ) (u : ℝ) :
    boxes h (fun v : ℝ => Complex.exp (z*(v:ℂ))) k u =
      (Complex.sinh (z*(h:ℂ))/(z*(h:ℂ)))^k * Complex.exp (z*(u:ℂ)) := by
  induction k generalizing u with
  | zero => simp [boxes]
  | succ k ih =>
    change box h (boxes h (fun v : ℝ => Complex.exp (z*(v:ℂ))) k) u = _
    have hfun := funext ih
    rw [hfun,box,intervalIntegral.integral_const_mul,Complex.real_smul]
    have he := box_exp hh hz u
    rw [box,Complex.real_smul] at he
    rw [pow_succ]
    linear_combination (Complex.sinh (z*(h:ℂ))/(z*(h:ℂ)))^k * he

end MertensBox
end

section

namespace MertensBox
open Real MeasureTheory Set

def OnIntervals (f : ℝ → ℝ) := ∀ a b : ℝ, IntervalIntegrable f volume a b

theorem continuous_box {h : ℝ} {f : ℝ → ℝ} (hf : OnIntervals f) : Continuous (box h f) := by
  let F := fun y : ℝ => ∫ v in (0:ℝ)..y, f v
  have hF : Continuous F := intervalIntegral.continuous_primitive hf 0
  have he : box h f = fun u => (2*h)⁻¹*(F (u+h)-F (u-h)) := by
    funext u
    have hjoin := intervalIntegral.integral_add_adjacent_intervals (hf 0 (u-h)) (hf (u-h) (u+h))
    change (2*h)⁻¹*(∫ v in (u-h)..(u+h), f v) = _
    dsimp [F]
    congr 1
    linarith only [hjoin]
  rw [he]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub
    (hF.comp (continuous_id.sub continuous_const)))

theorem intervals_boxes (h : ℝ) {f : ℝ → ℝ} (hf : OnIntervals f) (k : ℕ) :
    OnIntervals (boxes h f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fun a b => (continuous_box ih).intervalIntegrable a b

theorem boxes_mono {h : ℝ} (hh : 0<h) {f g : ℝ → ℝ} (hf : OnIntervals f) (hg : OnIntervals g)
    (k : ℕ) (u : ℝ) (hle : ∀ t ∈ Icc (u-k*h) (u+k*h), f t ≤ g t) :
    boxes h f k u ≤ boxes h g k u := by
  induction k generalizing u with
  | zero => exact hle u (by simp)
  | succ k ih =>
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(2*h)⁻¹)
    apply intervalIntegral.integral_mono_on (by linarith : u-h≤u+h)
      (intervals_boxes h hf k _ _) (intervals_boxes h hg k _ _)
    intro v hv
    apply ih
    intro t ht
    apply hle
    push_cast
    constructor <;> linarith only [hv.1,hv.2,ht.1,ht.2]

theorem boxes_add {h : ℝ} {f g : ℝ → ℝ} (hf : OnIntervals f) (hg : OnIntervals g)
    (k : ℕ) (u : ℝ) :
    boxes h (fun t => f t+g t) k u = boxes h f k u+boxes h g k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [boxes,box,smul_eq_mul]
    simp_rw [ih]
    rw [intervalIntegral.integral_add (intervals_boxes h hf k _ _) (intervals_boxes h hg k _ _)]
    ring

theorem boxes_scale (h c : ℝ) (f : ℝ → ℝ) (k : ℕ) (u : ℝ) :
    boxes h (fun t => c*f t) k u = c*boxes h f k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [boxes,box,smul_eq_mul]
    simp_rw [ih]
    rw [intervalIntegral.integral_const_mul]; ring

theorem boxes_const {h : ℝ} (hh : 0<h) (c : ℝ) (k : ℕ) (u : ℝ) :
    boxes h (fun _ => c) k u = c := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [boxes,box,smul_eq_mul]
    simp_rw [ih]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    field_simp <;> ring

private theorem avg_id {h : ℝ} (hh : 0<h) (u : ℝ) : box h id u = u := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z : ℝ => z^2/2) (f':=id) (a:=u-h) (b:=u+h)
    (fun t _ => by convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> norm_num <;> ring)
    (continuous_id.intervalIntegrable ..)
  unfold box
  rw [hi,smul_eq_mul]
  field_simp <;> ring

theorem boxes_id {h : ℝ} (hh : 0<h) (k : ℕ) (u : ℝ) : boxes h id k u = u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact (congrArg (fun g : ℝ → ℝ => box h g u) (funext ih)).trans (avg_id hh u)

private theorem avg_sq {h : ℝ} (hh : 0<h) (L u : ℝ) :
    box h (fun t : ℝ => (t-L)^2) u = (u-L)^2+h^2/3 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z : ℝ => (z-L)^3/3) (f':=fun z : ℝ => (z-L)^2) (a:=u-h) (b:=u+h)
    (fun t _ => by convert (((hasDerivAt_id t).sub_const L).pow 3).div_const 3 using 1 <;> norm_num <;> ring)
    ((show Continuous (fun t : ℝ => (t-L)^2) by fun_prop).intervalIntegrable ..)
  unfold box
  rw [hi,smul_eq_mul]
  field_simp <;> ring

theorem boxes_variance {h : ℝ} (hh : 0<h) (L : ℝ) (k : ℕ) (u : ℝ) :
    boxes h (fun t : ℝ => (t-L)^2) k u = (u-L)^2+k*h^2/3 := by
  induction k generalizing u with
  | zero => simp [boxes]
  | succ k ih =>
    change box h (boxes h (fun t : ℝ => (t-L)^2) k) u = _
    rw [funext ih]
    have hsum := boxes_add (h:=h) (f:=fun t : ℝ => (t-L)^2) (g:=fun _ => (k:ℝ)*h^2/3)
      (fun a b => (show Continuous (fun t : ℝ => (t-L)^2) by fun_prop).intervalIntegrable a b)
      (fun _ _ => intervalIntegrable_const) 1 u
    simp only [boxes] at hsum
    rw [hsum,avg_sq hh]
    have hc := boxes_const hh ((k:ℝ)*h^2/3) 1 u
    simp only [boxes] at hc
    rw [hc]
    push_cast; ring

end MertensBox
end

section

namespace MertensHighPsi

open Finset ArithmeticFunction Real

/-- First discrete integral of the Chebyshev function, with the normalization
of the truncated explicit formula. -/
noncomputable def integratedPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

private lemma psi_one_Icc (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  unfold Chebyshev.psi
  rfl

/-- Every secant slope of the first integral lies between the two endpoint values
of ψ, even when a summation bound is an integer. -/
theorem secant_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * Chebyshev.psi u ≤ integratedPsi v - integratedPsi u ∧
    integratedPsi v - integratedPsi u ≤ (v - u) * Chebyshev.psi v := by
  classical
  let U := Finset.Icc 1 ⌊u⌋₊
  let V := Finset.Icc 1 ⌊v⌋₊
  have incl : U ⊆ V := Finset.Icc_subset_Icc le_rfl (Nat.floor_mono huv)
  have above {n : ℕ} (hn : n ∈ V) (hnu : n ∉ U) : u < (n : ℝ) := by
    by_contra! h
    exact hnu (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, Nat.le_floor h⟩)
  rw [psi_one_Icc, psi_one_Icc]
  change (v-u) * (∑ n ∈ U, vonMangoldt n) ≤
      (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) - (∑ n ∈ U, (u-(n:ℝ))*vonMangoldt n) ∧
    (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) - (∑ n ∈ U, (u-(n:ℝ))*vonMangoldt n) ≤
      (v-u) * (∑ n ∈ V, vonMangoldt n)
  constructor
  · rw [le_sub_iff_add_le, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ n ∈ U, (v-(n:ℝ))*vonMangoldt n := by
        apply Finset.sum_congr rfl
        intro n _; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg incl (fun n hn _ =>
        mul_nonneg (sub_nonneg.mpr ((Nat.le_floor_iff (hu.trans huv)).mp
          (Finset.mem_Icc.mp hn).2)) (vonMangoldt_nonneg))
  · have hn : (∑ n ∈ U, -((u-(n:ℝ))*vonMangoldt n)) ≤
        ∑ n ∈ V, -((u-(n:ℝ))*vonMangoldt n) :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (fun n hn hnu =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (above hn hnu).le) vonMangoldt_nonneg))
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_le_neg_iff] at hn
    have he : (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) -
        (v-u) * (∑ n ∈ V, vonMangoldt n) = ∑ n ∈ V, (u-(n:ℝ))*vonMangoldt n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _; ring
    linarith only [he, hn]

/-- Three integrated error bounds with a common budget give a pointwise ψ estimate. -/
theorem desmooth_three {x h : ℝ} (hh : 0 < h) (hxh : 0 ≤ x-h)
    (hm : |integratedPsi (x-h) - (x-h)^2/2| ≤ h^2)
    (hz : |integratedPsi x - x^2/2| ≤ h^2)
    (hp : |integratedPsi (x+h) - (x+h)^2/2| ≤ h^2) :
    |Chebyshev.psi x - x| ≤ 5*h/2 := by
  have left := (secant_bounds hxh (show x-h ≤ x by linarith)).2
  have right := (secant_bounds (show 0 ≤ x by linarith) (show x ≤ x+h by linarith)).1
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  apply abs_le.mpr
  constructor
  · by_contra! hb
    nlinarith only [left, hm₂, hz₁, mul_pos hh (sub_pos.mpr hb)]
  · by_contra! hb
    nlinarith only [right, hz₁, hp₂, mul_pos hh (sub_pos.mpr hb)]

/-- Uniform de-smoothing from an integrated prime-number estimate with a fixed starting point. -/
theorem psi_of_integrated_high_sharp
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ Real.log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (Real.log y)^5)
    {x : ℝ} (hx : 0 < x) (hxL : 1000000 ≤ Real.log x) :
    |Chebyshev.psi x - x| ≤ (2.5e-7 : ℝ) * x / Real.log x := by
  let L := Real.log x
  let h := x / (10*L^2)
  change 1000000 ≤ L at hxL
  have hL : 0 < L := by linarith
  have hh : 0 < h := div_pos hx (by positivity)
  have hid : h * (10*L^2) = x := div_mul_cancel₀ x (by positivity)
  have hhalf : h ≤ x/2 := by
    have h2 : (2:ℝ) ≤ 10*L^2 := by nlinarith only [hxL, sq_nonneg (L-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hh.le, hid]
  have localBound {y : ℝ} (hlo : x/2 ≤ y) (hhi : y ≤ 2*x) :
      |integratedPsi y - y^2/2| ≤ h^2 := by
    have hy : 0 < y := by linarith
    have hlg : L-1 ≤ Real.log y := by
      have hl2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have hlog := Real.log_le_log (by positivity : 0 < x/2) hlo
      rw [Real.log_div hx.ne' (by norm_num)] at hlog
      change Real.log x - 1 ≤ Real.log y
      linarith only [hl2, hlog]
    have hyl : 999999 ≤ Real.log y := by linarith
    apply (hA y hy hyl).trans
    have hlhalf : L/2 ≤ Real.log y := by linarith
    apply (div_le_iff₀ (show 0 < (Real.log y)^5 by positivity)).mpr
    have hsq := pow_le_pow_left₀ hy.le hhi 2
    have hpow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hlhalf 5) (sq_nonneg h)
    have hiden : 100 * h^2 * L^4 = x^2 := by rw [← hid]; ring
    have hscale := mul_le_mul_of_nonneg_left (show 12800 ≤ L by linarith)
      (sq_nonneg x)
    nlinarith only [hsq, hpow, hscale, hiden, congrArg (fun z : ℝ => z*L) hiden]
  have hm := localBound (y := x-h) (by linarith) (by linarith)
  have hz := localBound (y := x) (by linarith) (by linarith)
  have hp := localBound (y := x+h) (by linarith) (by linarith)
  apply (desmooth_three hh (by linarith) hm hz hp).trans
  change 5 * h / 2 ≤ (2.5e-7 : ℝ) * x / L
  apply (le_div_iff₀ hL).mpr
  rw [← hid]
  have he := mul_le_mul_of_nonneg_left hxL (mul_nonneg hh.le hL.le)
  nlinarith only [he]

theorem psi_of_integrated_high
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ Real.log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (Real.log y)^5)
    {x : ℝ} (hx : 0 < x) (hxL : 1000000 ≤ Real.log x) :
    |Chebyshev.psi x - x| ≤ (2.5e-6 : ℝ) * x / Real.log x := by
  apply (psi_of_integrated_high_sharp hA hx hxL).trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul_of_nonneg_right (by norm_num) hx.le

end MertensHighPsi

end

section

open Real Finset MeasureTheory Filter Topology
open scoped Interval
open ArithmeticFunction hiding log
open MertensHighPsi GoldbachMertensSource

namespace WeightedSecondAbel

noncomputable def Q (x : ℝ) := integratedPsi x - x^2/2
noncomputable def r (x : ℝ) := Chebyshev.psi x - x
noncomputable abbrev K := GoldbachMertensSum.g
noncomputable def J (t : ℝ) : ℝ :=
  -(2/log t + 3/(log t)^2 + 2/(log t)^3)/t^3

private theorem kernel_deriv {t : ℝ} (ht : 2 ≤ t) : HasDerivAt K (J t) t := by
  have h : t ≠ 0 := by linarith
  have hl := (log_pos (by linarith : 1 < t)).ne'
  unfold K GoldbachMertensSum.g J
  convert (((hasDerivAt_log h).add_const 1).div
    (((hasDerivAt_id t).pow 2).mul ((hasDerivAt_log h).pow 2))
    (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 hl))) using 1
  · funext u
    dsimp
  · simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
    norm_num
    field_simp [h,hl]
    <;> ring

theorem J_nonpos {t : ℝ} (ht : 2 ≤ t) : J t ≤ 0 := by
  have h : 0 < t := by linarith
  have hl : 0 < log t := log_pos (by linarith)
  unfold J
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem J_cont {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn J (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1] : 1 < t)).ne'
  unfold J
  exact ContinuousAt.continuousWithinAt (by
    fun_prop (disch := first | assumption | exact pow_ne_zero _ ht0 | exact pow_ne_zero _ hlog))

private theorem p_cont {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn integratedPsi (Set.Icc a b) := by
  let f := fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, max (t-(n:ℝ)) 0 * vonMangoldt n
  have hf : Continuous f := by dsimp [f]; fun_prop
  apply hf.continuousOn.congr
  intro t ht
  have ht0 := ha.trans ht.1
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono ht.2)
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, max (t-(n:ℝ)) 0 * vonMangoldt n := by
      apply sum_congr rfl
      intro n hn
      rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff ht0).mp (mem_Icc.mp hn).2))]
    _ = f t := by
      apply sum_subset hsub
      intro n hn hnt
      have hnt' : t < (n:ℝ) := by
        by_contra! hh
        exact hnt (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor hh⟩)
      rw [max_eq_right (sub_nonpos.mpr hnt'.le),zero_mul]

private theorem p_right {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt integratedPsi (Chebyshev.psi x) (Set.Ioi x) x := by
  let f := fun t : ℝ => (t-x)*Chebyshev.psi x + integratedPsi x
  have hf : HasDerivAt f (Chebyshev.psi x) x := by
    dsimp only [f]
    simpa using (((hasDerivAt_id x).sub_const x).mul_const (Chebyshev.psi x)).add_const (integratedPsi x)
  apply hf.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp [f])
  have right : Set.Ioi x ∈ 𝓝[>] x := self_mem_nhdsWithin
  have left : Set.Iio ((⌊x⌋₊:ℝ)+1) ∈ 𝓝[>] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))
  filter_upwards [right,left] with t ht ht'
  change x < t at ht
  change t < (⌊x⌋₊:ℝ)+1 at ht'
  have hfloor : ⌊t⌋₊ = ⌊x⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono ht.le)
    apply Nat.lt_succ_iff.mp
    exact (Nat.floor_lt (hx.trans ht.le)).mpr (by simpa using ht')
  have hpsi : Chebyshev.psi t = Chebyshev.psi x := by simp [Chebyshev.psi,hfloor]
  obtain ⟨lo,hi⟩ := secant_bounds hx ht.le
  rw [hpsi] at hi
  dsimp [f]
  linarith only [lo,hi]

private theorem Q_right {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt Q (r x) (Set.Ioi x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp
  exact (p_right hx).sub hsq.hasDerivWithinAt

theorem Q_cont {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn Q (Set.Icc a b) :=
  (p_cont ha).sub ((continuous_id.pow 2).div_const 2).continuousOn

theorem integrated_by_parts {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, r t*K t) =
      Q b*K b - Q a*K a - ∫ t in a..b, Q t*J t := by
  have hc : ContinuousOn Q (Set.Icc a b) := Q_cont (by linarith)
  have hq : ContinuousOn Q (Set.uIcc a b) := Set.uIcc_of_le hab ▸ hc
  have hk : ContinuousOn K (Set.uIcc a b) :=
    Set.uIcc_of_le hab ▸ GoldbachMertensSum.g_continuousOn ha
  have hr : IntervalIntegrable r volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)
  have hj : IntervalIntegrable J volume a b := (J_cont ha).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hq hk (u' := r) (v' := J) (fun x hx => Q_right (by
      rw [min_eq_left hab] at hx; linarith only [hx.1,ha]))
    (fun x hx => (kernel_deriv (by
      rw [min_eq_left hab] at hx; linarith only [hx.1,ha])).hasDerivWithinAt) hr hj
  linarith only [h]

private theorem first_abel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ b - E₂Λ a = r b*GoldbachMertensSum.w b - r a*GoldbachMertensSum.w a +
      ∫ t in a..b, r t*K t := by
  have hc := GoldbachMertensSum.g_continuousOn (b:=b) ha
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ GoldbachMertensSum.w t :=
    fun _ ht => (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv GoldbachMertensSum.w) (Set.Icc a b) := by
    apply (hc.neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul vonMangoldt (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at hform
  have hint : (∫ t in a..b, deriv GoldbachMertensSum.w t * Chebyshev.psi t) =
      -(∫ t in a..b, Chebyshev.psi t*K t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv GoldbachMertensSum.w t * Chebyshev.psi t = -(Chebyshev.psi t*K t)
    rw [(GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv]
    ring
  rw [hint] at hform
  have hpsum : IntervalIntegrable (fun t => Chebyshev.psi t*K t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (Set.uIcc_of_le hab ▸ hc)
  have htsum : IntervalIntegrable (fun t => t*K t) volume a b :=
    GoldbachMertensSmooth.baseline_integrable ha hab
  have hrint : (∫ t in a..b, r t*K t) = (∫ t in a..b, Chebyshev.psi t*K t) -
      ∫ t in a..b, t*K t := by
    simp only [r, sub_mul]
    exact intervalIntegral.integral_sub hpsum htsum
  have hsum : (∑ n ∈ Finset.Ioc 0 ⌊a⌋₊, vonMangoldt n / ((n:ℝ)*log n)) +
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n)) =
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n) := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hsum' : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, GoldbachMertensSum.w n * vonMangoldt n) =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n) := by
    apply sum_congr rfl
    intro n _; unfold GoldbachMertensSum.w; ring
  rw [hsum'] at hform
  have baseline := GoldbachMertensSmooth.baseline ha hab
  change b*GoldbachMertensSum.w b-a*GoldbachMertensSum.w a +
    (∫ t in a..b,t*K t) = _ at baseline
  rw [hrint]
  unfold E₂Λ r
  linarith only [hform,hsum,baseline]

/-- Signed second-order Abel summation. The finite endpoint includes a possible
von Mangoldt jump, since the derivative used above is the right derivative. -/
theorem finite_identity {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ a = E₂Λ b + r a*GoldbachMertensSum.w a + Q a*K a -
      r b*GoldbachMertensSum.w b - Q b*K b + ∫ t in a..b, Q t*J t := by
  linarith only [first_abel ha hab, integrated_by_parts ha hab]

end WeightedSecondAbel

end

section

namespace MertensBox
open Real

abbrev CriticalZero := UnconditionalZeroTail.CriticalZero

noncomputable def logQ (u : ℝ) : ℝ :=
  exp (-2*u) * WeightedSecondAbel.Q (exp u)

noncomputable def spectralTerm (u : ℝ) (z : CriticalZero) : ℂ :=
  (analyticOrderNatAt riemannZeta z.val : ℂ) * Complex.exp ((z.val-1)*(u:ℂ)) /
    (z.val*(z.val+1))

noncomputable def logRemainder (u : ℝ) : ℝ :=
  logQ u + (∑' z : CriticalZero, spectralTerm u z).re

private theorem cancel_power (u : ℝ) (z : ℂ) :
    (exp (-2*u) : ℂ) * (exp u : ℂ) ^ (z+1) = Complex.exp ((z-1)*(u:ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_ne_zero _)),
    ←Complex.ofReal_log (exp_pos u).le,Real.log_exp,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A normalized spectral formula for the first integral with a complex
error bound; the summation includes every nontrivial zero with multiplicity. -/
theorem normalized_spectrum {u : ℝ} (hu : Real.log 2 ≤ u) :
    Summable (spectralTerm u) ∧
    ‖(logQ u : ℂ) + ∑' z : CriticalZero, spectralTerm u z‖ ≤ 4*exp (-u) := by
  let x := exp u
  let d := exp (-2*u)
  let A := MertensHighPsi.integratedPsi x
  let B := x^2/2
  let f := fun z : CriticalZero => (analyticOrderNatAt riemannZeta z.val : ℂ) *
    (x:ℂ)^(z.val+1)/(z.val*(z.val+1))
  have h2 : 2 ≤ x := (Real.log_le_iff_le_exp (by norm_num)).mp hu
  obtain ⟨hf,he⟩ := GoldbachRealPsi.first_premise x h2
  change Summable f at hf
  change ‖(A:ℂ)-((B:ℂ)-∑' z : CriticalZero,f z)‖ ≤ 4*x at he
  have hterm (z : CriticalZero) : (d:ℂ)*f z = spectralTerm u z := by
    dsimp only [spectralTerm,f,x,d]
    calc _ = (analyticOrderNatAt riemannZeta z.val : ℂ) *
          ((exp (-2*u) : ℂ) * (exp u : ℂ)^(z.val+1))/(z.val*(z.val+1)) := by ring
         _ = _ := by rw [cancel_power]
  have hts : (d:ℂ)*(∑' z : CriticalZero, f z) = ∑' z : CriticalZero, spectralTerm u z := by
    rw [←tsum_mul_left]; exact tsum_congr hterm
  have hd : 0 < d := exp_pos _
  refine ⟨(hf.mul_left (d:ℂ)).congr hterm,?_⟩
  have hq : logQ u = d*(A-B) := rfl
  calc ‖(logQ u : ℂ) + ∑' z : CriticalZero, spectralTerm u z‖ =
         ‖(d:ℂ)*((A:ℂ)-((B:ℂ)-∑' z : CriticalZero,f z))‖ := by
           rw [hq,Complex.ofReal_mul,Complex.ofReal_sub,←hts]
           congr 1; ring
       _ = d*‖(A:ℂ)-((B:ℂ)-∑' z : CriticalZero,f z)‖ := by
         rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.le]
       _ ≤ d*(4*x) := mul_le_mul_of_nonneg_left he hd.le
       _ = 4*exp (-u) := by
         dsimp only [d,x]
         calc _ = 4*(exp (-2*u)*exp u) := by ring
              _ = _ := by rw [←Real.exp_add]; congr 2; ring

/-- Real form used under the logarithmic smoothing integral. -/
theorem log_expansion {u : ℝ} (hu : Real.log 2 ≤ u) :
    Summable (spectralTerm u) ∧
    logQ u = -(∑' z : CriticalZero, spectralTerm u z).re + logRemainder u ∧
    |logRemainder u| ≤ 4*exp (-u) := by
  obtain ⟨hs,hr⟩ := normalized_spectrum hu
  refine ⟨hs,by unfold logRemainder; ring,?_⟩
  have h := (Complex.abs_re_le_norm ((logQ u : ℂ)+∑' z : CriticalZero, spectralTerm u z)).trans hr
  simpa only [Complex.add_re,Complex.ofReal_re,logRemainder] using h

end MertensBox
end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private abbrev Z := {s : ℂ // riemannXi s = 0}

private noncomputable def k (s : ℂ) : ℝ := (1 / (1 - s) + 1 / s).re

private theorem k_floor (s : Z) : 1 / (1 + s.1.im ^ 2) ≤ k s.1 := by
  obtain ⟨h₀, h₁⟩ := riemannXi_zero_re_mem s.2
  have est (u : ℝ) (hp : 0 < u) (hu : u ≤ 1) :
      u / (1 + s.1.im ^ 2) ≤ u / (u ^ 2 + s.1.im ^ 2) := by
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have hs := est s.1.re h₀ h₁.le
  have ht := est (1 - s.1.re) (by linarith) (by linarith)
  unfold k
  simp only [one_div, Complex.add_re, Complex.inv_re, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub,
    ← pow_two, neg_sq]
  calc
    _ = (1 - s.1.re)/(1 + s.1.im^2) + s.1.re/(1 + s.1.im^2) := by ring
    _ ≤ _ := add_le_add ht hs

theorem mult_pos (s : {z : ℂ // riemannXi z = 0}) : 0 < analyticOrderNatAt riemannXi s.1 := by
  have hd : AnalyticOnNhd ℂ riemannXi Set.univ := differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have h₀ : analyticOrderAt riemannXi (1 : ℂ) = 0 :=
    (hd 1 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr (by rw [riemannXi_one]; norm_num)
  have hfin := hd.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) (Set.mem_univ s.1) (by rw [h₀]; simp)
  have hne := analyticOrderAt_ne_zero.mpr ⟨hd s.1 (Set.mem_univ _), s.2⟩
  apply Nat.pos_of_ne_zero
  intro he
  exact hne (by rw [← ENat.natCast_toNat hfin, ← show analyticOrderNatAt riemannXi s.1 =
    (analyticOrderAt riemannXi s.1).toNat from rfl, he, Nat.cast_zero])

theorem weighted_budget (F : Finset {s : ℂ // riemannXi s = 0}) :
    ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) * (1 / (1 + s.1.im ^ 2)) < 1 / 20 := by
  have hh := hasSum_hadamard_riemannXi (s := 1) (by rw [riemannXi_one]; norm_num)
  rw [deriv_div_riemannXi_one] at hh
  have hr : HasSum (fun s : Z => (analyticOrderNatAt riemannXi s.1 : ℝ) * k s.1)
      (2 * xiConst) := by
    convert Complex.hasSum_re hh using 1
    · funext s
      simp only [k, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    · simp; ring
  have hn (s : Z) : 0 ≤ k s.1 := le_trans (by positivity) (k_floor s)
  calc
    _ ≤ ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) * k s.1 := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (k_floor s) (Nat.cast_nonneg _)
    _ ≤ 2 * xiConst := sum_le_hasSum F (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hn s)) hr
    _ < _ := two_mul_xiConst_lt

private theorem sum_budget (F : Finset Z) :
    ∑ s ∈ F, 1 / (1 + s.1.im ^ 2) < 1 / 20 := by
  apply lt_of_le_of_lt _ (weighted_budget F)
  exact Finset.sum_le_sum fun s _ =>
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast mult_pos s)

/-- Unconditional: every zero of the completed xi function has ordinate squared > 39.
    Both reflected zeros contribute to the positive Hadamard kernel at s=1. -/
theorem xi_im_sq_gt_39 {s : ℂ} (hz : riemannXi s = 0) : 39 < s.im ^ 2 := by
  classical
  let z : Z := ⟨s, hz⟩
  let w : Z := ⟨1 - s, by rw [riemannXi_one_sub, hz]⟩
  have hs := sum_budget {z}
  simp only [Finset.sum_singleton] at hs
  change 1 / (1 + s.im ^ 2) < 1 / 20 at hs
  have hp : 0 < 1 + s.im ^ 2 := by positivity
  have h19 := (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 20)).mp hs
  have hd : z ≠ w := by
    intro h
    have hi := congrArg (fun a : Z => a.1.im) h
    change s.im = (1 - s).im at hi
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hi
    have h0 : s.im = 0 := by linarith
    rw [h0] at h19
    norm_num at h19
  have h := sum_budget {z, w}
  rw [Finset.sum_pair hd] at h
  change 1 / (1 + s.im ^ 2) + 1 / (1 + (1 - s).im ^ 2) < 1 / 20 at h
  simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_sq] at h
  rw [← add_div] at h
  have := (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 20)).mp h
  linarith

/-- Uniform reciprocal-square mass, with multiplicities. -/
theorem ordinate_square_budget (F : Finset {s : ℂ // riemannXi s = 0}) :
    ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) / s.1.im ^ 2 < 2/39 := by
  have hlocal (s : Z) : 1 / s.1.im ^ 2 ≤ (40/39) * (1 / (1+s.1.im^2)) := by
    have h39 := xi_im_sq_gt_39 s.2
    have hp : 0 < s.1.im^2 := by linarith
    rw [mul_one_div, div_le_div_iff₀ hp (by positivity)]
    linarith
  calc
    _ ≤ ∑ s ∈ F, (40/39) * ((analyticOrderNatAt riemannXi s.1 : ℝ) * (1/(1+s.1.im^2))) := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ = (analyticOrderNatAt riemannXi s.1 : ℝ) * (1/s.1.im^2) := by ring
        _ ≤ _ := by
          simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hlocal s) (Nat.cast_nonneg (analyticOrderNatAt riemannXi s.1))
    _ < (40/39) * (1/20) := by
      rw [← Finset.mul_sum]
      exact mul_lt_mul_of_pos_left (weighted_budget F) (by norm_num)
    _ = _ := by norm_num

private theorem xi_zero {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) (hz : riemannZeta s = 0) :
    riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at h₀
  have h1 : s ≠ 1 := by rintro rfl; simp at h₁
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hΛ : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (Gammaℝ_ne_zero_of_re_pos h₀)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]

/-- An off-line nontrivial zeta zero belongs to a quartet. Hence none has squared
    ordinate at most 79. No zero census and no RH hypothesis enter this estimate. -/
theorem off_line_im_sq_gt_79 {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hoff : s.re ≠ 1/2) : 79 < s.im ^ 2 := by
  classical
  have hξ := xi_zero h₀ h₁ hz
  have hξc : riemannXi (starRingEnd ℂ s) = 0 := by
    apply xi_zero (by simpa using h₀) (by simpa using h₁)
    rw [riemannZeta_conj, hz, map_zero]
  let a : Z := ⟨s, hξ⟩
  let b : Z := ⟨starRingEnd ℂ s, hξc⟩
  let c : Z := ⟨1-s, by rw [riemannXi_one_sub, hξ]⟩
  let d : Z := ⟨1-starRingEnd ℂ s, by rw [riemannXi_one_sub, hξc]⟩
  have hn : s.im ≠ 0 := by
    intro h
    have := xi_im_sq_gt_39 hξ
    rw [h] at this; norm_num at this
  have hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    repeat' constructor
    all_goals
      intro h
      have hr := congrArg (fun z : Z => z.1.re) h
      have hi := congrArg (fun z : Z => z.1.im) h
      dsimp [a,b,c,d] at hr hi
      first | exact hn (by linarith only [hi]) | exact hoff (by linarith only [hr])
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hdistinct
  have hh := sum_budget {a,b,c,d}
  simp [hab,hac,had,hbc,hbd,hcd] at hh
  simp only [← one_div] at hh
  change 1/(1+s.im^2) +
    (1/(1+(starRingEnd ℂ s).im^2) +
    (1/(1+(1-s).im^2) + 1/(1+(1-starRingEnd ℂ s).im^2))) < 1/20 at hh
  simp only [Complex.conj_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg, neg_sq] at hh
  have h : 4/(1+s.im^2) < 1/20 := by convert hh using 1 <;> ring
  have := (div_lt_div_iff₀ (by positivity : 0 < 1+s.im^2) (by norm_num : (0:ℝ)<20)).mp h
  linarith

end MertensLowZero

end

section

namespace MertensBox
open Real Complex SchoenfeldRH

noncomputable abbrev boxHeight : ℝ := 5000000
def BoxHyp : Prop := ∀ z : CriticalZero, |z.val.im| ≤ boxHeight → z.val.re ≤ 4/5

noncomputable def mass (z : CriticalZero) : ℝ :=
  (analyticOrderNatAt riemannZeta z.val : ℝ) / |z.val.im|^2
noncomputable def highMass (z : CriticalZero) : ℝ :=
  if boxHeight < |z.val.im| then mass z else 0
noncomputable def amp (z : CriticalZero) : ℂ :=
  (analyticOrderNatAt riemannZeta z.val : ℂ)/(z.val*(z.val+1))

theorem critical_countable : Countable CriticalZero := by
  letI : Countable {z : ℂ // riemannXi z = 0} := countable_riemannXi_zeros
  let e := XiZetaOrder.zeroEquiv riemannXi
    (fun t h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) riemannXi_zero_re_mem
  exact Countable.of_equiv {z : ℂ // riemannXi z = 0} e

theorem ordinate_gt_six (z : CriticalZero) : 6 < |z.val.im| := by
  have hξ := (XiZetaOrder.zero_iff riemannXi
    (fun t h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) z.val
    ⟨z.property.1,z.property.2.1⟩).mp z.property.2.2
  have hs := MertensLowZero.xi_im_sq_gt_39 hξ
  by_contra! hn
  have hh := pow_le_pow_left₀ (abs_nonneg _) hn 2
  nlinarith only [hs,hh,sq_abs z.val.im]

theorem mass_nonneg (z : CriticalZero) : 0 ≤ mass z := by unfold mass; positivity

theorem highMass_nonneg (z : CriticalZero) : 0 ≤ highMass z := by
  unfold highMass; split <;> first | exact mass_nonneg z | exact le_rfl

private theorem finite_tail (F : Finset CriticalZero) {T : ℝ} (hT : 3≤T)
    (hF : ∀ z∈F, T < |z.val.im|) : ∑ z∈F, mass z ≤ 2*(Real.log T+5)/T :=
  UnconditionalZeroTail.transported_tail riemannXi differentiable_riemannXi
    (fun t h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) riemannXi_zero_re_mem
    xiConst two_mul_xiConst_lt T hT (fun _ h => hasSum_hadamard_riemannXi h)
    (re_logDeriv_riemannXi_le (by linarith)) F hF

private theorem finite_all (F : Finset CriticalZero) : ∑ z∈F,mass z ≤ 5 := by
  have hh := finite_tail F (T:=3) le_rfl (fun z _ => (by linarith only [ordinate_gt_six z]))
  linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]

theorem mass_summable : Summable mass := summable_of_sum_le mass_nonneg finite_all
theorem mass_total : ∑' z, mass z ≤ 5 := Real.tsum_le_of_sum_le mass_nonneg finite_all

private theorem logH : Real.log boxHeight ≤ 16 := by
  apply (Real.log_le_iff_le_exp (by norm_num [boxHeight])).mpr
  calc
    boxHeight ≤ (2.7:ℝ)^16 := by norm_num [boxHeight]
    _ ≤ Real.exp 1^16 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
    _ = _ := by rw [←Real.exp_nat_mul]; norm_num

private theorem finite_high (F : Finset CriticalZero) : ∑ z∈F,highMass z ≤ 42/boxHeight := by
  classical
  unfold highMass
  rw [← Finset.sum_filter]
  have hh := finite_tail (F.filter fun z => boxHeight < |z.val.im|) (by norm_num [boxHeight] : 3≤boxHeight)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  exact hh.trans (div_le_div_of_nonneg_right (by linarith only [logH]) (by norm_num [boxHeight]))

theorem highMass_summable : Summable highMass := summable_of_sum_le highMass_nonneg finite_high
theorem highMass_total : ∑' z, highMass z ≤ 42/boxHeight :=
  Real.tsum_le_of_sum_le highMass_nonneg finite_high

theorem amp_le (z : CriticalZero) : ‖amp z‖ ≤ mass z := by
  have hp := (show (0:ℝ)<6 by norm_num).trans (ordinate_gt_six z)
  have hden : |z.val.im|^2 ≤ ‖z.val‖*‖z.val+1‖ := by
    rw [pow_two]
    apply mul_le_mul (Complex.abs_im_le_norm _) _ hp.le (norm_nonneg _)
    simpa using Complex.abs_im_le_norm (z.val+1)
  unfold amp mass
  rw [norm_div,norm_mul,Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp 2) hden

theorem spectralTerm_eq (u : ℝ) (z : CriticalZero) :
    spectralTerm u z = amp z * Complex.exp ((z.val-1)*(u:ℂ)) := by
  unfold spectralTerm amp; ring

theorem norm_term_factor (u : ℝ) (z : CriticalZero) :
    ‖spectralTerm u z‖ = ‖amp z‖*Real.exp ((z.val.re-1)*u) := by
  rw [spectralTerm_eq, norm_mul, Complex.norm_exp]
  simp

theorem norm_term_mass {u : ℝ} (hu : 0≤u) (z : CriticalZero) :
    ‖spectralTerm u z‖ ≤ mass z := by
  rw [norm_term_factor]
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (amp_le z)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.property.2.1.le) hu

theorem low_exp {u : ℝ} (hu : 0≤u) (box : BoxHyp) {z : CriticalZero} (hz : |z.val.im|≤boxHeight) :
    Real.exp ((z.val.re-1)*u) ≤ Real.exp (-u/5) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (box z hz) hu]

theorem abs_logQ {u : ℝ} (hu : 99≤u) (box : BoxHyp) :
    |logQ u| ≤ 4*Real.exp (-u) + 5*Real.exp (-u/5) + 42/boxHeight := by
  have h0 : 0≤u := by linarith
  have h2 : Real.log 2 ≤ u := by linarith only [hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := Real.exp_pos (-u/5)
  have hmajor (z : CriticalZero) : ‖spectralTerm u z‖ ≤ Real.exp (-u/5)*mass z + highMass z := by
    by_cases hz : boxHeight < |z.val.im|
    · rw [highMass,if_pos hz]
      exact (norm_term_mass h0 z).trans (le_add_of_nonneg_left (mul_nonneg he.le (mass_nonneg z)))
    · rw [highMass,if_neg hz,add_zero,norm_term_factor,mul_comm]
      exact mul_le_mul (low_exp h0 box (le_of_not_gt hz)) (amp_le z) (norm_nonneg _) he.le
  have hbound := (mass_summable.mul_left (Real.exp (-u/5))).add highMass_summable
  have hn := hbound.of_nonneg_of_le (fun z => norm_nonneg _) hmajor
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hmajor hbound)
  rw [(mass_summable.mul_left (Real.exp (-u/5))).tsum_add highMass_summable,tsum_mul_left] at hsum
  obtain ⟨_, hq,hr⟩ := log_expansion h2
  rw [hq]
  calc
    _ ≤ |(∑' z,spectralTerm u z).re|+|logRemainder u| := by
      simpa only [abs_neg] using abs_add_le (-(∑' z,spectralTerm u z).re) (logRemainder u)
    _ ≤ _ := by linarith only [Complex.abs_re_le_norm (∑' z,spectralTerm u z), hsum,
      mul_le_mul_of_nonneg_left mass_total he.le, highMass_total, hr]

end MertensBox

end

section

namespace MertensBox
open MeasureTheory Real

noncomputable def multiplier (h : ℝ) (w : ℂ) : ℂ :=
  Complex.sinh (w*(h:ℂ))/(w*(h:ℂ))

private theorem real_single_mode {h : ℝ} (hh : 0<h) (w C : ℂ) (hw : w≠0) (u : ℝ) :
    box h (fun t : ℝ => (C*Complex.exp (w*(t:ℂ))).re) u =
      (C*multiplier h w*Complex.exp (w*(u:ℂ))).re := by
  let e := fun t : ℝ => Complex.exp (w*(t:ℂ))
  have hc : Continuous (fun t => C*e t) := by dsimp only [e]; fun_prop
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) (u-h) (u+h))
  change (∫ t in (u-h)..(u+h), (C*e t).re) = (∫ t in (u-h)..(u+h), C*e t).re at hre
  rw [intervalIntegral.integral_const_mul] at hre
  have he := boxes_exp hh hw 1 u
  change (2*h)⁻¹ • (∫ t in (u-h)..(u+h), e t) = multiplier h w ^ 1 * e u at he
  rw [pow_one,Complex.real_smul] at he
  change (2*h)⁻¹*(∫ t in (u-h)..(u+h), (C*e t).re) = (C*multiplier h w*e u).re
  rw [hre,mul_assoc,←he]
  have H : C*((((2*h)⁻¹:ℝ):ℂ)*(∫ t in (u-h)..(u+h),e t)) =
      (((2*h)⁻¹:ℝ):ℂ)*(C*(∫ t in (u-h)..(u+h),e t)) := by ring
  rw [H,Complex.re_ofReal_mul]

theorem real_mode_boxes {h : ℝ} (hh : 0<h) (w C : ℂ) (hw : w≠0) (k : ℕ) (u : ℝ) :
    boxes h (fun t : ℝ => (C*Complex.exp (w*(t:ℂ))).re) k u =
      (C*multiplier h w^k*Complex.exp (w*(u:ℂ))).re := by
  induction k generalizing u with
  | zero => simp [boxes]
  | succ k ih =>
    change box h (boxes h (fun t : ℝ => (C*Complex.exp (w*(t:ℂ))).re) k) u = _
    rw [funext ih,real_single_mode hh w (C*multiplier h w^k) hw u,pow_succ]
    ring_nf

theorem boxes_sum_real {ι : Type*} {h : ℝ} (hh : 0 < h) (F : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (k : ℕ) (u : ℝ) :
    boxes h (fun t => ∑ z ∈ F, g z t) k u = ∑ z ∈ F, boxes h (g z) k u := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using boxes_const hh 0 k u
  | @insert z F hz ih =>
    simp only [Finset.sum_insert hz]
    rw [boxes_add (fun a b => (hg z).intervalIntegrable a b)
      (fun a b => (continuous_finsetSum _ (fun i _ => hg i)).intervalIntegrable a b), ih]

theorem spectral_real_derivative (z : CriticalZero) (u : ℝ) :
    HasDerivAt (fun t => (spectralTerm t z).re)
      (((z.val-1)*spectralTerm u z).re) u := by
  let w := z.val-1
  have hg := (((hasDerivAt_id u).ofReal_comp).const_mul w).cexp
  have hp := hg.const_mul (amp z)
  have hD : HasDerivAt (fun t => spectralTerm t z) (w*spectralTerm u z) u := by
    simp_rw [spectralTerm_eq]
    convert hp using 1 <;> first | rfl | (dsimp only [id_eq,w]; push_cast; ring)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hD

end MertensBox
end

section

namespace MertensSineMode
open Real MertensBox

private theorem norm_sinh_sq (w : ℂ) :
    ‖Complex.sinh w‖^2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
  have hr : (Complex.sinh w).re = Real.sinh w.re * Real.cos w.im := by
    simp only [Complex.sinh,Complex.div_ofNat_re,Complex.sub_re,Complex.exp_re,
      Complex.neg_re,Complex.neg_im,Real.cos_neg,Real.sinh_eq]
    ring
  have hi : (Complex.sinh w).im = Real.cosh w.re * Real.sin w.im := by
    simp only [Complex.sinh,Complex.div_ofNat_im,Complex.sub_im,Complex.exp_im,
      Complex.neg_re,Complex.neg_im,Real.sin_neg,Real.cosh_eq]
    ring
  rw [Complex.sq_norm,Complex.normSq_apply,hr,hi,← sq,← sq,mul_pow,mul_pow,Real.cosh_sq]
  nlinarith only [congrArg (fun y : ℝ => Real.sinh w.re ^ 2 * y) (Real.sin_sq_add_cos_sq w.im)]

private theorem sinh_small {h : ℝ} (hh : 0<h) (hsmall : h ≤ 1e-5) :
    Real.sinh h ≤ 2*h := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=h)
    (by rw [abs_of_pos hh]; linarith only [hsmall]))).2
  have hm := Real.add_one_le_exp (-h)
  rw [Real.sinh_eq]
  nlinarith only [he,hm,mul_nonneg hh.le (sub_nonneg.mpr hsmall),hh]

/-- At any frequency interval where the sine numerator has a smaller bound,
the box transform inherits that bound before taking its second power. -/
theorem multiplier_sq_le {h A : ℝ} (hh : 0<h) (hsmall : h ≤ 1e-5) (z : CriticalZero)
    (hA : |Real.sin (h*|z.val.im|)| ≤ A) :
    ‖MertensBox.multiplier h (z.val-1)‖^2 ≤ (4*h^2+A^2)/(h*|z.val.im|)^2 := by
  let w := (z.val-1)*(h:ℂ)
  have hr : |w.re| ≤ h := by
    simp only [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,Complex.one_re,abs_mul,abs_of_pos hh]
    have hβ : |z.val.re-1| ≤ 1 := abs_le.mpr ⟨by linarith only [z.property.1],by linarith only [z.property.2.1]⟩
    exact (mul_le_mul_of_nonneg_right hβ hh.le).trans_eq (one_mul h)
  have hi : w.im = h*z.val.im := by simp [w,mul_comm]
  have hsi : |Real.sin w.im| ≤ A := by
    rw [hi]
    by_cases hg : 0 ≤ z.val.im
    · simpa [abs_of_nonneg hg] using hA
    · simpa [abs_of_neg (lt_of_not_ge hg)] using hA
  have hsh : |Real.sinh w.re| ≤ 2*h := by
    rw [Real.abs_sinh]
    exact (Real.sinh_le_sinh.mpr hr).trans (sinh_small hh hsmall)
  have hnum : ‖Complex.sinh w‖^2 ≤ 4*h^2 + A^2 := by
    rw [norm_sinh_sq]
    have a := pow_le_pow_left₀ (abs_nonneg _) hsi 2
    have b := pow_le_pow_left₀ (abs_nonneg _) hsh 2
    rw [sq_abs] at a b
    nlinarith only [a,b]
  have hγ : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hd : h*|z.val.im| ≤ ‖w‖ := by
    rw [← abs_of_pos hh, ← abs_mul, ← hi]
    exact Complex.abs_im_le_norm w
  change ‖Complex.sinh w / w‖^2 ≤ _
  rw [norm_div, div_pow]
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (pow_le_pow_left₀ (by positivity) hd 2)

private theorem abs_sin_shift (u : ℝ) (k : ℕ) :
    |Real.sin (u-k*Real.pi)| = |Real.sin u| := by
  rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
  norm_num

theorem abs_sin_le_shift (u : ℝ) (k : ℕ) :
    |Real.sin u| ≤ |u-k*Real.pi| := by
  rw [← abs_sin_shift u k]
  exact Real.abs_sin_le_abs

end MertensSineMode
end

section

namespace MertensCountedBand

theorem grid_start : grid 16 = 4 := by norm_num [grid_eq]

theorem grid_end : grid 800 = (2:ℝ)^100 := by norm_num [grid_eq]

theorem grid_next (n : ℕ) : grid (n+1) = upper n := by
  rw [grid_eq,upper_eq]
  have parts (k : ℕ) : Nat.mod k 8 + 8*(k/8) = k := Nat.mod_add_div k 8
  have small (k : ℕ) : Nat.mod k 8 < 8 := Nat.mod_lt k (by decide)
  have a := parts n
  have b := parts (n+1)
  have c := small n
  have d := small (n+1)
  by_cases hi : Nat.mod n 8 = 7
  · have hdiv : (n+1)/8 = n/8+1 := by omega
    have hmod : Nat.mod (n+1) 8 = 0 := by omega
    rw [hdiv,hmod,hi,pow_succ]
    push_cast
    ring
  · have hdiv : (n+1)/8 = n/8 := by omega
    have hmod : Nat.mod (n+1) 8 = Nat.mod n 8+1 := by omega
    rw [hdiv,hmod]
    push_cast
    ring

theorem grid_le_upper (n : ℕ) : grid n ≤ upper n := by
  rw [grid_eq,upper_eq]
  gcongr <;> norm_num

theorem grid_mono : Monotone grid := monotone_nat_of_le_succ (fun n => by
  rw [grid_next]; exact grid_le_upper n)

theorem grid_ge_four {n : ℕ} (hn : n∈Finset.Ico 16 800) : 4 ≤ grid n := by
  simpa only [grid_start] using grid_mono (Finset.mem_Ico.mp hn).1

end MertensCountedBand

end

section

namespace MertensE064
open Real Finset MertensCountedBand

theorem boxFactor_nonneg (t : ℝ) : 0 ≤ boxFactor t := by
  unfold boxFactor
  exact le_min zero_le_one (div_nonneg (le_min (sq_nonneg _) (by positivity)) (sq_nonneg _))

theorem profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile t := by
  unfold profile
  have h := boxFactor_nonneg t
  positivity

private theorem phase_sine {n : ℕ} (hn : n<800) {t : ℝ}
    (hg : grid n≤t) (hG : t≤upper n) (hk : phase n≠0) :
    |Real.sin (halfWidth*t)| ≤ radius n := by
  obtain ⟨hu,hl⟩ := phase_radii hn hk
  have hpi : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d4]
  have h₁ := mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (Nat.cast_nonneg (phase n) (α:=ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg (phase n) (α:=ℝ))
  have h₃ := mul_le_mul_of_nonneg_left hg (by norm_num [halfWidth] : 0 ≤ halfWidth)
  have h₄ := mul_le_mul_of_nonneg_left hG (by norm_num [halfWidth] : 0 ≤ halfWidth)
  apply (MertensSineMode.abs_sin_le_shift _ (phase n)).trans
  apply abs_le.mpr
  constructor
  · have h := (sub_le_sub h₂ h₃).trans hl
    linarith only [h]
  · exact (sub_le_sub h₄ h₁).trans hu

theorem profile_le {n : ℕ} (hn : n∈Ico 16 800) {t : ℝ}
    (hg : grid n ≤ t) (hG : t ≤ upper n) : profile t ≤ multiplier n := by
  have hgp : 0 < grid n := by linarith only [grid_ge_four hn]
  have htp : 0 < t := hgp.trans_le hg
  have ha : 0 < halfWidth := by norm_num [halfWidth]
  let N := min ((1.000001:ℝ)^2) (4*halfWidth^2+Real.sin (halfWidth*t)^2)
  have hN : N ≤ numerator n := by
    rw [numerator_eq]
    by_cases hk : phase n=0
    · rw [if_pos hk]; apply min_le_left
    · rw [if_neg hk]
      have hs := phase_sine (Finset.mem_Ico.mp hn).2 hg hG hk
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs] at hsq
      exact (min_le_right _ _).trans (add_le_add_right hsq _)
  have hn0 : 0 ≤ numerator n := (show 0 ≤ N from le_min (sq_nonneg _) (by positivity)).trans hN
  have hu : (t+1)*boxFactor t ≤ upper n+1 := by
    calc _ ≤ (t+1)*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
         _ ≤ _ := by linarith only [hG]
  have hgeom : (t+1)/(halfWidth*t)^2 ≤ (grid n+1)/(halfWidth*grid n)^2 := by
    have h₁ := one_div_le_one_div_of_le hgp hg
    have h₂ := one_div_le_one_div_of_le (sq_pos_of_pos hgp) (pow_le_pow_left₀ hgp.le hg 2)
    calc _ = (1/t+1/t^2)/halfWidth^2 := by field_simp
         _ ≤ (1/grid n+1/(grid n)^2)/halfWidth^2 :=
             div_le_div_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg _)
         _ = _ := by field_simp
  have hv : (t+1)*boxFactor t ≤ (grid n+1)*numerator n/(halfWidth*grid n)^2 := by
    calc _ ≤ (t+1)*(N/(halfWidth*t)^2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
         _ ≤ (t+1)*(numerator n/(halfWidth*t)^2) :=
             mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN (sq_nonneg _)) (by linarith)
         _ = ((t+1)/(halfWidth*t)^2)*numerator n := by ring
         _ ≤ ((grid n+1)/(halfWidth*grid n)^2)*numerator n := mul_le_mul_of_nonneg_right hgeom hn0
         _ = _ := by ring
  unfold profile; rw [multiplier_eq]
  exact add_le_add (add_le_add_left (le_min hu hv) _)
    (div_le_div_of_nonneg_left (by norm_num) hgp hg)

end MertensE064

end

section

section
namespace MertensStechkin

noncomputable def shift (s : ℝ) : ℝ := (1 + Real.sqrt (1+4*s^2))/2
noncomputable def weight : ℝ := 1 / Real.sqrt 5
noncomputable def paired (s b y : ℝ) : ℝ :=
  (s-b)/((s-b)^2+y^2) + (s-1+b)/((s-1+b)^2+y^2)

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem shift_id {s : ℝ} (hs : 1 < s) :
    1 < shift s ∧ shift s*(shift s-1)=s^2 ∧ (2*shift s-1)^2=1+4*s^2 ∧
    weight*(2*shift s-1) ≤ s := by
  let d := Real.sqrt (1+4*s^2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = 1+4*s^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  have hd1 : 1 < d := by
    by_contra! h
    have h2 := (sq_le_sq₀ hd0 (by norm_num : (0:ℝ) ≤ 1)).2 h
    nlinarith [sq_pos_of_pos hs0]
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  have hsd : d ≤ s*Real.sqrt 5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h5,hd2]
    nlinarith [sq_nonneg (s-1)]
  have hshift : shift s = (1+d)/2 := rfl
  rw [hshift]
  constructor
  · linarith
  constructor
  · nlinarith only [hd2]
  constructor
  · convert hd2 using 1 <;> ring
  · rw [show 2*((1+d)/2)-1=d by ring]
    unfold weight
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ h5p).mpr hsd

private def denom (s b y : ℝ) := ((s-b)^2+y^2)*((s-1+b)^2+y^2)
private def q (s b : ℝ) := s*(s-1)+b*(1-b)

private theorem denom_pos {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    0 < denom s b y := by
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  unfold denom
  positivity

private theorem paired_eq {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    paired s b y = (2*s-1)*(q s b+y^2)/denom s b y := by
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  have d₁ : 0 < (s-b)^2+y^2 := by positivity
  have d₂ : 0 < (s-1+b)^2+y^2 := by positivity
  unfold paired q denom
  field_simp
  ring

private theorem denom_eq (s b y : ℝ) :
    denom s b y = (q s b-y^2)^2+(2*s-1)^2*y^2 := by
  unfold q denom
  ring

/-- The symmetrized contribution of each pair of zeros is nonnegative. -/
theorem paired_nonneg {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    0 ≤ paired s b y - weight * paired (shift s) b y := by
  obtain ⟨ht,hprod,hsq,hwt⟩ := shift_id hs
  have hs0 : 0 < s := by linarith
  let v := b*(1-b)
  let Q := q s b
  let x := y^2
  have hv : 0 ≤ v := mul_nonneg hb (by linarith)
  have hq : Q = s*(s-1)+v := rfl
  have hQ : 0 ≤ Q := by rw [hq]; positivity
  have hx : 0 ≤ x := sq_nonneg _
  have hqt : q (shift s) b = Q+s := by
    unfold q; rw [hprod,hq]; dsimp [v]; ring
  have hcert : (Q+x)*denom (shift s) b y - (Q+s+x)*denom s b y =
      s*(Q*(Q+s)+((2*s+1)*(s-1)+6*v)*x+x^2) := by
    rw [denom_eq,denom_eq,hqt,hsq]
    change (Q+x)*((Q+s-x)^2+(1+4*s^2)*x) - (Q+s+x)*((Q-x)^2+(2*s-1)^2*x) = _
    rw [hq]; ring
  have hnn : 0 ≤ (Q+x)*denom (shift s) b y - (Q+s+x)*denom s b y := by
    rw [hcert]; positivity
  have hr : (Q+s+x)/denom (shift s) b y ≤ (Q+x)/denom s b y :=
    (div_le_div_iff₀ (denom_pos ht hb hb') (denom_pos hs hb hb')).2 (by linarith)
  have hratio : 0 ≤ (Q+s+x)/denom (shift s) b y := by
    exact div_nonneg (by positivity) (denom_pos ht hb hb').le
  have hw : weight*(2*shift s-1) ≤ 2*s-1 := by linarith
  rw [sub_nonneg,paired_eq hs hb hb',paired_eq ht hb hb',hqt,mul_div_assoc,
    mul_div_assoc,←mul_assoc]
  exact mul_le_mul hw hr hratio (by linarith)

/-- At a zero's own ordinate one full distinguished reciprocal survives the difference. -/
theorem paired_isolate {s b : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    1/(s-b) ≤ paired s b 0 - weight * paired (shift s) b 0 := by
  obtain ⟨ht,hprod,_,hwt⟩ := shift_id hs
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  have t₁ : 0 < shift s-b := by linarith
  have t₂ : 0 < shift s-1+b := by linarith
  have hv := mul_nonneg hb (show 0 ≤ 1-b by linarith)
  have hq : (shift s-b)*(shift s-1+b) = s^2+b*(1-b) := by
    linear_combination hprod
  have hmul : weight*(2*shift s-1)*(s-1+b) ≤ (shift s-b)*(shift s-1+b) := by
    calc
      _ ≤ s*(s-1+b) := mul_le_mul_of_nonneg_right hwt h₂.le
      _ ≤ _ := by rw [hq]; nlinarith [mul_nonneg (by linarith : 0 ≤ s) (show 0≤1-b by linarith)]
  have hid (a : ℝ) (ha : 0<a) : a/(a^2+(0:ℝ)^2) = 1/a := by field_simp; ring
  unfold paired
  rw [hid _ h₁,hid _ h₂,hid _ t₁,hid _ t₂]
  have hbound : weight*(1/(shift s-b)+1/(shift s-1+b)) ≤ 1/(s-1+b) := by
    have hid' : 1/(shift s-b)+1/(shift s-1+b) =
        (2*shift s-1)/((shift s-b)*(shift s-1+b)) := by field_simp; ring
    rw [hid',←mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos t₁ t₂) h₂).2
    simpa only [one_mul] using hmul
  linarith only [hbound]

end MertensStechkin

end
end

section

namespace MertensStechkin

open Complex SchoenfeldRH

abbrev Root := {z : ℂ // riemannXi z = 0}
def atHeight (s t : ℝ) : ℂ := ⟨s,t⟩
noncomputable def xiRate (s t : ℝ) := (logDeriv riemannXi (atHeight s t)).re
noncomputable def completion (s t : ℝ) :=
  (1 / atHeight s t).re + (1 / (atHeight s t - 1)).re -
    Real.log Real.pi / 2 + (digamma (atHeight s t / 2)).re / 2
noncomputable def zetaRate (s t : ℝ) := (-logDeriv riemannZeta (atHeight s t)).re
noncomputable def contrast (s t : ℝ) := zetaRate s t - weight * zetaRate (shift s) t

theorem xi_conjugate (s : ℂ) : riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  have two_conj : starRingEnd ℂ (2:ℂ) = 2 := by
    calc starRingEnd ℂ (2:ℂ) = starRingEnd ℂ (1+1) := congrArg _ (by norm_num)
         _ = 1+1 := by rw [map_add,map_one]
         _ = (2:ℂ) := by norm_num
  rcases eq_or_ne s 0 with rfl | h0
  · simp [riemannXi_zero,two_conj]
  rcases eq_or_ne s 1 with rfl | h1
  · simp [riemannXi_one,two_conj]
  have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
  have h1' : starRingEnd ℂ s ≠ 1 := by
    intro h
    exact h1 (by simpa using congrArg (starRingEnd ℂ) h)
  rw [riemannXi_eq_mul_completedRiemannZeta h0' h1', riemannXi_eq_mul_completedRiemannZeta h0 h1,
    completedRiemannZeta_conj]
  simp [two_conj]

private theorem xi_deriv_conjugate (s : ℂ) :
    deriv riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannXi s) := by
  have he : ((starRingEnd ℂ) ∘ riemannXi ∘ (starRingEnd ℂ)) = riemannXi := by
    funext z
    simp [Function.comp_def, xi_conjugate]
  have h := congrFun (deriv_conj_conj (f := riemannXi)) (starRingEnd ℂ s)
  rw [he] at h
  simpa [Function.comp_def] using h

private theorem xi_deriv_reflect (s : ℂ) : deriv riemannXi (1-s) = -deriv riemannXi s := by
  have hd := (differentiable_riemannXi (1-s)).hasDerivAt.comp s
    ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
  have he : riemannXi ∘ (fun w : ℂ => 1-w) = riemannXi := funext riemannXi_one_sub
  change HasDerivAt (riemannXi ∘ (fun w : ℂ => 1-w)) _ s at hd
  rw [he] at hd
  have h := hd.deriv
  simp only [zero_sub, mul_neg, mul_one] at h
  rw [h, neg_neg]

private theorem reflected (s : ℂ) :
    (deriv riemannXi (1-starRingEnd ℂ s) / riemannXi (1-starRingEnd ℂ s)).re =
      -(deriv riemannXi s / riemannXi s).re := by
  rw [xi_deriv_reflect, riemannXi_one_sub, xi_deriv_conjugate, xi_conjugate,
    neg_div, ← map_div₀, Complex.neg_re, Complex.conj_re]

/-- Evaluate the Hadamard identity at points reflected across the critical line.
The constant and the regularizing terms cancel before any terms are selected. -/
theorem paired_hadamard {s : ℝ} (hs : 1 < s) (t : ℝ) :
    HasSum (fun z : Root => (analyticOrderNatAt riemannXi z.val : ℝ) *
      paired s z.val.re (t-z.val.im)) (2 * xiRate s t) := by
  let u := atHeight s t
  let v := 1-starRingEnd ℂ u
  have hu : riemannXi u ≠ 0 := fun h => (not_lt_of_ge hs.le) (riemannXi_zero_re_mem h).2
  have hv : riemannXi v ≠ 0 := by simpa [v,riemannXi_one_sub,xi_conjugate] using hu
  have H := Complex.hasSum_re ((hasSum_hadamard_riemannXi hu).sub (hasSum_hadamard_riemannXi hv))
  convert H using 1
  · funext z
    simp only [Pi.sub_apply, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.add_re]
    unfold paired
    simp only [u,v,atHeight,one_div,Complex.inv_re,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.conj_im,Complex.conj_re,zero_sub,neg_neg]
    ring_nf
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rw [show (deriv riemannXi v / riemannXi v).re = -(deriv riemannXi u / riemannXi u).re
      from reflected u]
    unfold xiRate
    rw [logDeriv_apply]
    dsimp only [u]
    ring

private theorem rate_decomposition {s : ℝ} (hs : 1<s) (t : ℝ) :
    zetaRate s t = completion s t - xiRate s t := by
  have h := congrArg Complex.re (logDeriv_riemannZeta_eq (s := atHeight s t) hs)
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at h
  unfold zetaRate completion xiRate
  rw [Complex.neg_re, logDeriv_apply,logDeriv_apply]
  linarith only [h]

theorem paired_budget {s : ℝ} (hs : 1<s) (t : ℝ) (F : Finset Root) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) *
       (paired s z.val.re (t-z.val.im) - weight * paired (shift s) z.val.re (t-z.val.im)))
      ≤ 2 * (xiRate s t - weight * xiRate (shift s) t) := by
  have ht := (shift_id hs).1
  have hh := (paired_hadamard hs t).sub ((paired_hadamard ht t).mul_left weight)
  have H : HasSum (fun z : Root => (analyticOrderNatAt riemannXi z.val : ℝ) *
       (paired s z.val.re (t-z.val.im) - weight * paired (shift s) z.val.re (t-z.val.im)))
       (2 * (xiRate s t - weight * xiRate (shift s) t)) := by
    convert hh using 1
    · funext z; ring
    · ring
  exact sum_le_hasSum F (fun z _ => mul_nonneg (Nat.cast_nonneg _)
    (paired_nonneg hs (riemannXi_zero_re_mem z.property).1.le
      (riemannXi_zero_re_mem z.property).2.le)) H

theorem contrast_bound {s : ℝ} (hs : 1<s) (t : ℝ) :
    contrast s t ≤ completion s t - weight * completion (shift s) t := by
  have h := paired_budget hs t ∅
  simp only [Finset.sum_empty] at h
  rw [contrast, rate_decomposition hs, rate_decomposition (shift_id hs).1]
  linarith only [h]

/-- At the height of an off-line zero, retain both reflected zeros. -/
theorem isolate_contrast {s : ℝ} (hs : 1<s) {ρ : ℂ} (hz : riemannXi ρ = 0)
    (hb : 1/2 < ρ.re) :
    contrast s ρ.im + 1/(s-ρ.re) ≤ completion s ρ.im - weight * completion (shift s) ρ.im := by
  classical
  let z : Root := ⟨ρ,hz⟩
  let w : Root := ⟨1-starRingEnd ℂ ρ, by rw [riemannXi_one_sub,xi_conjugate,hz,map_zero]⟩
  have ha : z ≠ w := by
    intro he
    have hh := congrArg (fun j : Root => j.val.re) he
    change ρ.re = (1-starRingEnd ℂ ρ).re at hh
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hh
    linarith
  have H := paired_budget hs ρ.im {z,w}
  simp only [Finset.sum_insert (by simpa using ha : z ∉ ({w} : Finset Root)), Finset.sum_singleton] at H
  let B := fun (b : ℝ) => paired s b 0 - weight * paired (shift s) b 0
  have hwim : w.val.im = ρ.im := by simp [w]
  have hwre : w.val.re = 1-ρ.re := by simp [w]
  have hb' := riemannXi_zero_re_mem hz
  have hiso : 1/(s-ρ.re) ≤ B ρ.re := paired_isolate hs hb'.1.le hb'.2.le
  have symmP (a b : ℝ) : paired a (1-b) 0 = paired a b 0 := by
    unfold paired
    rw [show a-(1-b)=a-1+b by ring,show a-1+(1-b)=a-b by ring,add_comm]
  have hzre : z.val.re = ρ.re := rfl
  have hzim : z.val.im = ρ.im := rfl
  rw [hwim,hwre,hzre,hzim,sub_self,symmP,symmP] at H
  have hweight : 0 ≤ B ρ.re := (div_nonneg zero_le_one (by linarith only [hs,hb'.2]) : 0 ≤ 1/(s-ρ.re)).trans hiso
  have hmult (a : Root) : (1:ℝ) ≤ (analyticOrderNatAt riemannXi a.val : ℝ) := by
    exact_mod_cast MertensLowZero.mult_pos a
  change (analyticOrderNatAt riemannXi z.val : ℝ) * B ρ.re +
    (analyticOrderNatAt riemannXi w.val : ℝ) * B ρ.re ≤ _ at H
  have hpz := le_mul_of_one_le_left hweight (hmult z)
  have hpw := le_mul_of_one_le_left hweight (hmult w)
  rw [contrast, rate_decomposition hs,rate_decomposition (shift_id hs).1]
  linarith only [hiso,H,hpz,hpw]

end MertensStechkin
end

section

namespace MertensStechkin

open Complex

noncomputable def D (σ t : ℝ) : ℝ := (-logDeriv riemannZeta (⟨σ,t⟩ : ℂ)).re

/-- Fourier coefficients of the nonnegative fourth-degree polynomial. -/
def weighted (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  47 * f 0 + 80 * f t + 49 * f (2*t) + 20 * f (3*t) + 4 * f (4*t)

theorem polynomial_identity (t : ℝ) :
    weighted Real.cos t = 2 * (1 + Real.cos t)^2 * (1 + 4 * Real.cos t)^2 := by
  have h4 : Real.cos (4*t) = 2 * (2 * Real.cos t ^ 2 - 1)^2 - 1 := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul, Real.cos_two_mul]
  unfold weighted
  rw [Real.cos_zero, Real.cos_two_mul, Real.cos_three_mul, h4]
  ring

private noncomputable def term (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ,t⟩ n).re

private theorem term_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    term σ t n = ArithmeticFunction.vonMangoldt n * Real.exp (-σ * Real.log n) *
      Real.cos (t * Real.log n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)).symm
  have hre : (Complex.log (n : ℂ)).re = Real.log (n : ℝ) := congrArg Complex.re hlog
  have him : (Complex.log (n : ℂ)).im = 0 := congrArg Complex.im hlog
  rw [term, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero hnC]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, hre, him, mul_comm, mul_assoc]

private theorem term_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (term σ t) (D σ t) := by
  have hs : 1 < (⟨σ,t⟩ : ℂ).re := hσ
  rw [D, logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

private theorem term_nonneg (σ τ κ t : ℝ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (n : ℕ) :
    0 ≤ weighted (fun y => term σ y n - κ * term τ y n) t := by
  by_cases hn : n = 0
  · subst n
    simp [weighted, term]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hL := Real.log_nonneg hnR
  have hle : Real.exp (-τ * Real.log n) ≤ Real.exp (-σ * Real.log n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hστ) hL)
  have hkm : κ * Real.exp (-τ * Real.log n) ≤ Real.exp (-τ * Real.log n) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hκ
  have hp : 0 ≤ weighted Real.cos (t * Real.log n) := by rw [polynomial_identity]; positivity
  have hh := mul_nonneg (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    (sub_nonneg.mpr (hkm.trans hle))) hp
  apply le_trans hh
  apply le_of_eq
  simp [weighted, term_factor _ _ hn, mul_assoc]
  ring

/-- Positivity of the difference of the two weighted logarithmic derivatives.
The argument even allows negative κ; only its upper bound is used. -/
theorem contrast_nonneg {σ τ κ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (t : ℝ) :
    0 ≤ weighted (fun y => D σ y - κ * D τ y) t := by
  have H (y : ℝ) : HasSum (fun n => term σ y n - κ * term τ y n) (D σ y - κ * D τ y) :=
    (term_sum hσ y).sub ((term_sum (hσ.trans_le hστ) y).mul_left κ)
  have hsum := (((((H 0).mul_left 47).add ((H t).mul_left 80)).add
    ((H (2*t)).mul_left 49)).add ((H (3*t)).mul_left 20)).add ((H (4*t)).mul_left 4)
  unfold weighted
  rw [← hsum.tsum_eq]
  exact tsum_nonneg (term_nonneg σ τ κ t hστ hκ)

end MertensStechkin

end

section

namespace MertensStechkin
open Complex Real

theorem weight_bounds : (4/9 : ℝ) ≤ weight ∧ weight ≤ 1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)
  have h1 : Real.sqrt 5 ≤ 9/4 := by nlinarith
  have h2 : 2 ≤ Real.sqrt 5 := by nlinarith
  unfold weight
  constructor
  · apply (le_div_iff₀ hp).2; linarith
  · apply (div_le_iff₀ hp).2; linarith

/-- The degree-four polynomial isolates the nearest off-line zero after the
    Stechkin difference. The two analytic bounds appear explicitly here. -/
theorem degree_four_region
    (hreal : ∀ {s : ℝ}, 1<s → s≤4/3 → contrast s 0 ≤ 1/(s-1)-1/5)
    (hcomp : ∀ {s t : ℝ}, 1<s → s≤4/3 → 14≤|t| →
      completion s t - weight * completion (shift s) t ≤
        (1-weight)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2)
    {ρ : ℂ} (hz : riemannXi ρ = 0) (hb : 1/2 < ρ.re) (ht : 14 ≤ |ρ.im|) :
    ρ.re ≤ 1-1/(10*Real.log |ρ.im|) := by
  let t := ρ.im
  let L := Real.log |t|
  have htab : 0 < |t| := by change 14 ≤ |t| at ht; linarith
  have hL1 : 1 ≤ L :=
    (Real.le_log_iff_exp_le htab).2 ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 14).trans ht)
  have hL : 0 < L := by linarith
  let s := 1+1/(3*L)
  have hs : 1<s := by
    have hd : 0<1/(3*L) := by positivity
    dsimp only [s]; linarith
  have hs' : s≤4/3 := by
    have h' : 1/(3*L) ≤ 1/3 := by
      apply (div_le_div_iff₀ (by positivity : 0<3*L) (by norm_num : (0:ℝ)<3)).2
      linarith
    dsimp only [s]; linarith
  have hshift := shift_id hs
  have hst : s ≤ shift s := by
    by_contra! hh
    have hsq := mul_self_le_mul_self (by linarith [hshift.1] : 0 ≤ shift s) hh.le
    nlinarith only [hsq,hshift.1,hshift.2.1]
  have hw := weight_bounds
  have hlower : 0 ≤ 1-weight := by linarith
  have hc (k : ℝ) (hk : 1 ≤ k) (hk' : k≤4) :
      completion s (k*t)-weight*completion (shift s) (k*t) ≤
        (1-weight)*L/2+18/(k*14)^2 := by
    have hkp : 0 < k := by linarith
    have habs : |k*t|=k*|t| := by rw [abs_mul,abs_of_pos hkp]
    have h14 : 14 ≤ |k*t| := by
      rw [habs]; exact ht.trans (le_mul_of_one_le_left htab.le hk)
    have hlog : Real.log (|k*t|/(2*Real.pi)) ≤ L := by
      apply Real.log_le_log (div_pos (by linarith) (by positivity))
      rw [habs]; apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
      calc k*|t| ≤ (2*Real.pi)*|t| := by
             exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) htab.le
           _ = _ := mul_comm _ _
    have hsq : (k*14)^2 ≤ (k*t)^2 := by
      have := pow_le_pow_left₀ (by positivity : 0≤k*14)
        (mul_le_mul_of_nonneg_left ht hkp.le) 2
      simpa only [mul_pow,sq_abs] using this
    calc _ ≤ _ := hcomp hs hs' h14
         _ ≤ _ := add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hlower) (by norm_num))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
  have h1 := hc 1 (by norm_num) (by norm_num)
  norm_num only [one_mul] at h1
  have hi := isolate_contrast hs hz hb
  change contrast s t + 1/(s-ρ.re) ≤ completion s t - weight*completion (shift s) t at hi
  have h1' := hi.trans h1
  have h2 := (contrast_bound hs (2*t)).trans (hc 2 (by norm_num) (by norm_num))
  have h3 := (contrast_bound hs (3*t)).trans (hc 3 (by norm_num) (by norm_num))
  have h4 := (contrast_bound hs (4*t)).trans (hc 4 (by norm_num) (by norm_num))
  have h0 := hreal hs hs'
  have hpos : 0 ≤ weighted (contrast s) t :=
    contrast_nonneg hs hst (by linarith : weight≤1) t
  unfold weighted at hpos
  have hmain : 80*(1/(s-ρ.re)) ≤ 47*(1/(s-1)) +
      153/2*((1-weight)*L) := by
    linarith only [hpos,h0,h1',h2,h3,h4]
  have hinv : 1/(s-1)=3*L := by dsimp [s]; field_simp <;> ring
  rw [hinv] at hmain
  have hwl := mul_le_mul_of_nonneg_right hw.1 hL.le
  have hden : 0<s-ρ.re := by linarith only [hs,(SchoenfeldRH.riemannXi_zero_re_mem hz).2]
  have hfinal : 80/(s-ρ.re) ≤ 367/2 * L := by
    rw [show 80/(s-ρ.re) = 80*(1/(s-ρ.re)) by ring]
    nlinarith only [hmain,hwl]
  have hmul := (div_le_iff₀ hden).mp hfinal
  have hprod : (s-1)*L = 1/3 := by dsimp [s]; field_simp <;> ring
  have hu : 1/(10*L) ≤ 1-ρ.re := by
    apply (div_le_iff₀ (by positivity : 0<10*L)).2
    nlinarith only [hmul,hprod]
  change ρ.re ≤ 1 - 1/(10*L)
  linarith only [hu]

end MertensStechkin
end

section

namespace MertensStechkin

open Complex

def StirlingBound : Prop := ∀ {w : ℂ}, 0 < w.re → 1/2 ≤ |w.im| →
  ‖Complex.digamma w - Complex.log w + (1/2 : ℂ)/w‖ ≤ 3/w.im^2

/-- Adapted from the Apache-2.0 `ZetaZeroCountExplicit`, checkout 860e05d, with
signed ordinates and the full range of the source's vertical Stirling bound. -/
theorem abs_digamma_re_sub_log_le (hSt : StirlingBound) {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 1/2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 9 / (2 * t ^ 2) := by
  let w : ℂ := (a : ℂ) + t * I
  have ha0 : 0 < a := by linarith
  have ht0 : t ≠ 0 := by intro hh; norm_num [hh] at ht
  have ht2pos : 0 < t^2 := sq_pos_of_ne_zero ht0
  have hre : w.re = a := by simp [w]
  have him : w.im = t := by simp [w]
  have hw : 0 < w.re := by simpa [hre] using ha0
  have hD : 0 < a ^ 2 + t ^ 2 := by positivity
  have hmain := hSt hw (by simpa [him] using ht)
  rw [him] at hmain
  have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
      a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
    have h := (Complex.abs_re_le_norm _).trans hmain
    simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
  have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
      Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
    have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      field_simp
      ring
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
    have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
      div_le_div_of_nonneg_right ha2 (sq_nonneg t)
    ring_nf at hq hl0 hl1 ⊢
    constructor <;> linarith
  have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
      a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
  rw [abs_le] at hR ⊢
  change -(9 / (2 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
    (Complex.digamma w).re - Real.log t ≤ 9 / (2 * t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  ring_nf at hR hlog hi ⊢
  constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2,
    sq_nonneg t⁻¹]

noncomputable def completionAt (σ t : ℝ) : ℝ :=
  (1 / (⟨σ,t⟩:ℂ)).re + (1 / ((⟨σ,t⟩:ℂ)-1)).re - Real.log Real.pi/2 +
    (Complex.digamma ((⟨σ,t⟩:ℂ)/2)).re/2

private theorem completion_bounds (hSt : StirlingBound) {a t : ℝ} (ha : 1 ≤ a)
    (ha' : a ≤ 3) (ht : 14 ≤ |t|) :
    Real.log (|t| / (2*Real.pi))/2 - 9/t^2 ≤ completionAt a t ∧
    completionAt a t ≤ Real.log (|t| / (2*Real.pi))/2 + (9+2*a-1)/t^2 := by
  have ht0 : t ≠ 0 := by intro h; norm_num [h] at ht
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht0
  have hg := abs_digamma_re_sub_log_le hSt (a:=a/2) (t:=t/2) (by linarith)
    (by linarith) (by rw [abs_div]; norm_num; linarith)
  have harg : (((a/2 : ℝ):ℂ) + ((t/2 : ℝ):ℂ) * I) = (⟨a,t⟩:ℂ)/2 := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [harg, ← Real.log_abs (t/2), abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  have hlog : Real.log (|t|/(2*Real.pi)) = Real.log (|t|/2) - Real.log Real.pi := by
    rw [← Real.log_div (by positivity : |t|/2 ≠ 0) Real.pi_pos.ne']; congr 1; ring
  have hrec (r : ℝ) : (1/(⟨r,t⟩:ℂ)).re = r/(r^2+t^2) := by
    simp [one_div, Complex.inv_re, Complex.normSq_apply, pow_two]
  have hsub : ((⟨a,t⟩:ℂ)-1) = (⟨a-1,t⟩:ℂ) := by apply Complex.ext <;> simp
  have hu (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r/(r^2+t^2) ∧ r/(r^2+t^2) ≤ r/t^2 :=
    ⟨by positivity, div_le_div_of_nonneg_left hr ht2 (by linarith only [sq_nonneg r])⟩
  have hga := abs_le.mp hg
  have hnum : 9/(2*(t/2)^2) = 18/t^2 := by ring
  rw [hnum] at hga
  unfold completionAt
  rw [hsub, hrec, hrec, hlog]
  have h₁ := hu a (by linarith)
  have h₂ := hu (a-1) (by linarith)
  have hadd : (9+2*a-1)/t^2 = 9/t^2 + a/t^2 + (a-1)/t^2 := by ring
  rw [hadd]
  have h18 : 18/t^2 = 2*(9/t^2) := by ring
  rw [h18] at hga
  constructor <;> linarith only [hga.1,hga.2,h₁.1,h₁.2,h₂.1,h₂.2]

theorem completion_difference_of_stirling (hSt : StirlingBound) {σ τ κ t : ℝ}
    (hs₁ : 1 ≤ σ) (hs₂ : σ ≤ 2) (ht₁ : 1 ≤ τ) (ht₂ : τ ≤ 3)
    (hk₁ : 0 ≤ κ) (hk₂ : κ ≤ 1/2) (ht : 14 ≤ |t|) :
    completionAt σ t - κ*completionAt τ t ≤
      (1-κ)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2 := by
  have hs := (completion_bounds hSt hs₁ (by linarith) ht).2
  have hτ := (completion_bounds hSt ht₁ ht₂ ht).1
  have hm := mul_le_mul_of_nonneg_left hτ hk₁
  have hb : (9+2*σ-1)/t^2 ≤ 12/t^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hκ : κ * (9/t^2) ≤ (1/2) * (9/t^2) := mul_le_mul_of_nonneg_right hk₂ (by positivity)
  have h18 : 12/t^2 + (1/2)*(9/t^2) ≤ 18/t^2 := by
    rw [show 12/t^2 + (1/2)*(9/t^2) = (33/2)/t^2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  nlinarith only [hs,hm,hb,hκ,h18]

/-- Explicit completion factor in the differenced pole budget. -/
theorem completion_difference {σ τ κ t : ℝ}
    (hs₁ : 1 ≤ σ) (hs₂ : σ ≤ 2) (ht₁ : 1 ≤ τ) (ht₂ : τ ≤ 3)
    (hk₁ : 0 ≤ κ) (hk₂ : κ ≤ 1/2) (ht : 14 ≤ |t|) :
    completionAt σ t - κ*completionAt τ t ≤
      (1-κ)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2 :=
  completion_difference_of_stirling
    (fun {_} hw ht => Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw ht)
    hs₁ hs₂ ht₁ ht₂ hk₁ hk₂ ht

end MertensStechkin

end

section

namespace MertensZeroRegion

open Complex SchoenfeldRH

abbrev XiZero := {z : ℂ // riemannXi z = 0}

private theorem inv_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg h (Complex.normSq_nonneg _)

/-- The positive terms in the real Hadamard identity bound any finite subsum of poles. -/
theorem xi_pole_budget {s : ℂ} (hs : 1 < s.re) (F : Finset XiZero) :
    ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * (1 / (s - z.val)).re ≤
      (deriv riemannXi s / riemannXi s).re + xiConst := by
  have hξ : riemannXi s ≠ 0 := fun h => (not_lt_of_ge hs.le) (riemannXi_zero_re_mem h).2
  have hsum := Complex.hasSum_re (hasSum_hadamard_riemannXi hξ)
  have hfull : HasSum (fun z : XiZero => (analyticOrderNatAt riemannXi z.val : ℝ) *
      ((1 / (s - z.val)).re + (1 / z.val).re))
      ((deriv riemannXi s / riemannXi s).re + xiConst) := by
    simpa only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, zero_mul, sub_zero] using hsum
  have h₁ (z : XiZero) : 0 ≤ (1 / (s - z.val)).re :=
    inv_re_nonneg (by simp only [Complex.sub_re]; linarith [(riemannXi_zero_re_mem z.property).2])
  have h₂ (z : XiZero) : 0 ≤ (1 / z.val).re :=
    inv_re_nonneg (riemannXi_zero_re_mem z.property).1.le
  calc
    _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) *
        ((1 / (s - z.val)).re + (1 / z.val).re) := by
      exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (h₂ z)) (Nat.cast_nonneg _))
    _ ≤ _ := sum_le_hasSum F (fun z _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (h₁ z) (h₂ z))) hfull

/-- A local upper bound for the logarithmic derivative of zeta, with the selected
    zero contributions kept on the left. -/
theorem zeta_pole_budget {s : ℂ} (hs : 1 < s.re) (F : Finset XiZero) :
    (-logDeriv riemannZeta s).re +
        ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * (1 / (s-z.val)).re ≤
      (1 / s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
        (digamma (s / 2)).re / 2 + xiConst := by
  have h := congrArg Complex.re (logDeriv_riemannZeta_eq hs)
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at h
  rw [Complex.neg_re, logDeriv_apply]
  linarith only [h, xi_pole_budget hs F]

end MertensZeroRegion

end

section

/-!
The classical de la Vallée Poussin positivity inequality, specialized to ζ.
The termwise argument follows `GoldbachZeroFree.logDerivative_three_nonneg`
in the Apache-2.0 `goldbach-proofs` repository, at revision 860e05d.
-/

namespace MertensZeta

open Complex

private noncomputable def term (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ, t⟩ n).re

private theorem term_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    term σ t n = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
      ((n : ℂ) ^ (-(t : ℂ) * I)).re := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : -(⟨σ, t⟩ : ℂ) = ((-σ : ℝ) : ℂ) + (-(t : ℂ) * I) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [term, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hs,
    Complex.cpow_add _ _ hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnR,
    Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul]
  simp [Complex.mul_re]

private theorem positive_terms (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * term σ 0 n + 4 * term σ t n + term σ (2 * t) n := by
  by_cases hn : n = 0
  · subst n
    simp [term]
  let z := (n : ℂ) ^ (-(t : ℂ) * I)
  let w := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp [Complex.mul_re]
  have hd : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = z ^ 2 := by
    rw [show -((2 * t : ℝ) : ℂ) * I = (2 : ℂ) * (-(t : ℂ) * I) by push_cast; ring]
    exact Complex.cpow_ofNat_mul (n : ℂ) 2 (-(t : ℂ) * I)
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    simpa [← Complex.sq_norm, hz] using (Complex.normSq_apply z).symm
  have hpoly : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
    rw [pow_two, Complex.mul_re]
    nlinarith only [hnorm, sq_nonneg (1 + z.re)]
  have hw : 0 ≤ w := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  simp only [term_factor _ _ hn, hd, ofReal_zero, neg_zero, zero_mul, cpow_zero,
    one_re, mul_one]
  change 0 ≤ 3 * w + 4 * (w * z.re) + w * (z ^ 2).re
  calc
    0 ≤ w * (3 + 4 * z.re + (z ^ 2).re) := mul_nonneg hw hpoly
    _ = _ := by ring

private theorem sum_term {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (term σ t) (-logDeriv riemannZeta (⟨σ, t⟩ : ℂ)).re := by
  have hs : 1 < (⟨σ, t⟩ : ℂ).re := hσ
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

/-- Positivity of the weighted logarithmic derivatives at heights `0`, `t` and `2*t`. -/
theorem zeta_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (⟨σ, 0⟩ : ℂ)).re +
      4 * (-logDeriv riemannZeta (⟨σ, t⟩ : ℂ)).re +
      (-logDeriv riemannZeta (⟨σ, 2 * t⟩ : ℂ)).re := by
  have h₀ := (sum_term hσ 0).mul_left 3
  have h₁ := (sum_term hσ t).mul_left 4
  have h₂ := sum_term hσ (2 * t)
  rw [← ((h₀.add h₁).add h₂).tsum_eq]
  exact tsum_nonneg (positive_terms σ t)

end MertensZeta

end

section

namespace MertensStechkin

open Complex SchoenfeldRH

private theorem real_digamma {a : ℝ} (ha : 1/2 < a) (h1 : a ≤ 1) :
    (digamma (a : ℂ)).re ≤ 1 - 1/a - Real.eulerMascheroniConstant := by
  let f (k : ℕ) := 1/((k:ℝ)+1) - 1/((k:ℝ)+a)
  have hsC := Complex.hasSum_re (P4.hasSum_digamma (w := (a:ℂ)) ha)
  have hs : HasSum f ((digamma (a:ℂ)).re + Real.eulerMascheroniConstant) := by
    convert hsC using 1
    · ext k
      rw [show 1/((k:ℂ)+1) - 1/((k:ℂ)+(a:ℂ)) = ((f k : ℝ):ℂ) by
        dsimp [f]; push_cast; rfl] <;> rfl
    · simp [digamma_one]
  have hneg (k : ℕ) : f k ≤ 0 := by
    have hk0 : 0 < (k:ℝ) + a := by have := k.cast_nonneg (α:=ℝ); linarith
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hk0 (by linarith only [h1]))
  have hh := sum_le_hasSum ({0}:Finset ℕ) (f:=fun k => -f k) (fun k _ => neg_nonneg.mpr (hneg k)) hs.neg
  simp [f] at hh
  rw [one_div]
  linarith only [hh]

/-- At the real Fourier frequency the negative constant survives the Euler and
Hadamard estimates. This also bounds the differenced logarithmic derivative. -/
theorem difference_at_zero {σ τ κ : ℝ} (hs : 1 < σ) (hs₂ : σ ≤ 2)
    (ht : 1 < τ) (hk : 0 ≤ κ) :
    (-logDeriv riemannZeta (⟨σ,0⟩ : ℂ)).re - κ * (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re
      ≤ 1/(σ-1) - 1/5 := by
  have hpos₀ := MertensZeta.zeta_three_four_one ht 0
  simp only [mul_zero] at hpos₀
  have hpos : 0 ≤ (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re := by linarith only [hpos₀]
  have h := MertensZeroRegion.zeta_pole_budget (s := (σ:ℂ)) hs ∅
  have hg := real_digamma (a:=σ/2) (by linarith) (by linarith)
  have hpi : 1 ≤ Real.log Real.pi :=
    (Real.le_log_iff_exp_le Real.pi_pos).2 (Real.exp_one_lt_three.le.trans Real.pi_gt_three.le)
  have hrec (r : ℝ) : (1/(r:ℂ)).re = 1/r := by norm_cast
  rw [show (σ:ℂ)-1 = ((σ-1:ℝ):ℂ) by push_cast; rfl,
      show (σ:ℂ)/2 = ((σ/2:ℝ):ℂ) by push_cast; rfl,
      hrec σ, hrec (σ-1)] at h
  simp only [Finset.sum_empty, add_zero] at h
  have hid : 1/(σ/2) = 2/σ := by ring
  rw [hid] at hg
  rw [show 2/σ = 2*(1/σ) by ring] at hg
  change (-logDeriv riemannZeta (σ:ℂ)).re - κ * (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re ≤ _
  linarith only [h, hg, hpi, Real.one_half_lt_eulerMascheroniConstant,
    two_mul_xiConst_lt, mul_nonneg hk hpos]

end MertensStechkin

end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private theorem deriv_reflect (s : ℂ) : deriv riemannXi (1-s) = -deriv riemannXi s := by
  have hd := (differentiable_riemannXi (1-s)).hasDerivAt.comp s
    ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
  have he : riemannXi ∘ (fun w : ℂ => 1 - w) = riemannXi := funext riemannXi_one_sub
  change HasDerivAt (riemannXi ∘ (fun w : ℂ => 1 - w)) _ s at hd
  rw [he] at hd
  have h := hd.deriv
  simp only [zero_sub, mul_neg, mul_one] at h
  rw [h, neg_neg]

/-- A centered, second-order pole sum. Subtraction at reflected points cancels the
    regularizing terms before any summation or rearrangement of zeros. -/
theorem centered_moment (a : ℝ) (ha : 0 < a)
    (hs : riemannXi (1/2 + (a : ℂ)) ≠ 0) :
    HasSum (fun z : {w : ℂ // riemannXi w = 0} =>
      (analyticOrderNatAt riemannXi z.val : ℂ) / ((a : ℂ)^2 - (z.val - 1/2)^2))
      ((deriv riemannXi (1/2 + (a : ℂ)) / riemannXi (1/2 + (a : ℂ))) / (a : ℂ)) := by
  let s : ℂ := 1/2 + (a : ℂ)
  have hh : riemannXi s ≠ 0 := hs
  have hr : riemannXi (1-s) ≠ 0 := by rwa [riemannXi_one_sub]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have H := ((hasSum_hadamard_riemannXi hh).sub
    (hasSum_hadamard_riemannXi hr)).div_const (2*(a : ℂ))
  convert H using 1
  · funext z
    have h1 : s - z.val ≠ 0 := sub_ne_zero.mpr (fun h => hh (h ▸ z.property))
    have h2 : 1-s-z.val ≠ 0 := sub_ne_zero.mpr (fun h => hr (h ▸ z.property))
    have hz : z.val ≠ 0 := riemannXi_zero_ne_zero z.property
    have he : (a : ℂ)^2 - (z.val - 1/2)^2 = -((s-z.val)*(1-s-z.val)) := by dsimp [s]; ring
    rw [he]
    field_simp [h1,h2,hz,ha']
    dsimp [s]
    ring
  · rw [riemannXi_one_sub, deriv_reflect, neg_div]
    dsimp [s]
    ring

end MertensLowZero

end

section

namespace MertensLowZero

open SchoenfeldRH Complex

abbrev XiZeros := {z : ℂ // riemannXi z = 0}

noncomputable def gapKernel (z : ℂ) : ℝ :=
  (1 / ((0.25 : ℂ) - (z-1/2)^2) - 1 / ((90.25 : ℂ) - (z-1/2)^2)).re

/-- The difference of two regularized moments of all zeros has this exact value. -/
theorem gap_sum :
    HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1)
      (2 * xiConst - (deriv riemannXi (10 : ℂ) / riemannXi 10).re / 9.5) := by
  have h1 : riemannXi 1 ≠ 0 := by rw [riemannXi_one]; norm_num
  have h10 : riemannXi (10 : ℂ) ≠ 0 := by
    intro h
    have hh := (riemannXi_zero_re_mem h).2
    norm_num at hh
  have A : HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℂ) /
      ((0.25 : ℂ) - (z.1-1/2)^2)) (2 * (xiConst : ℂ)) := by
    convert centered_moment (1/2) (by norm_num) (by norm_num; exact h1) using 1
    · funext z; norm_num
    · norm_num [deriv_div_riemannXi_one]; ring
  have B : HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℂ) /
      ((90.25 : ℂ) - (z.1-1/2)^2)) ((deriv riemannXi 10 / riemannXi 10) / (9.5 : ℝ)) := by
    convert centered_moment 9.5 (by norm_num) (by norm_num; exact h10) using 1
    · funext z; norm_num
    · norm_num
  convert Complex.hasSum_re (A.sub B) using 1
  · funext z
    simp only [gapKernel, div_eq_mul_inv, one_mul, Complex.sub_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_sub]
  · rw [Complex.sub_re, Complex.div_ofReal]
    simp


end MertensLowZero

end

section

section

namespace LowZeroKernelNumerics

/-- Real part of the two resolvents used in the difference of xi kernels. -/
theorem real_inv_product (A B c : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re =
      (A * B - c ^ 2) / ((A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2)) := by
  have hAc : 0 < A ^ 2 + c ^ 2 := by positivity
  have hBc : 0 < B ^ 2 + c ^ 2 := by positivity
  simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp only [← sq]
  field_simp

/-- A positive lower bound, uniform in the height, with a rational constant. -/
theorem rational_lower {A B c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : 129 * c ^ 2 ≤ A * B) (hAc : 39 * c ^ 2 ≤ A ^ 2)
    (hBc : 360 * c ^ 2 ≤ B ^ 2) :
    (0.964 : ℝ) / (A * B) ≤ ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re := by
  rw [real_inv_product A B c hA hB]
  have posAB := mul_pos hA hB
  have posD : 0 < (A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2) := by positivity
  apply (div_le_div_iff₀ posAB posD).2
  have huu : A ^ 2 + c ^ 2 ≤ 40 / 39 * A ^ 2 := by linarith only [hAc]
  have hvv : B ^ 2 + c ^ 2 ≤ 361 / 360 * B ^ 2 := by linarith only [hBc]
  have hd := mul_le_mul huu hvv (by positivity) (by positivity)
  have hn : (128 / 129 : ℝ) * (A * B) ≤ A * B - c ^ 2 := by linarith only [hAB]
  calc
    (0.964 : ℝ) * ((A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2)) ≤ _ :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = (0.964 * (40 / 39) * (361 / 360) : ℝ) * (A * B) ^ 2 := by ring
    _ ≤ (128 / 129 : ℝ) * (A * B) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = ((128 / 129 : ℝ) * (A * B)) * (A * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn posAB.le

/-- For a zero with squared height above 39 the kernel is positive.
At height at most 14 a quartet contributes more than 0.00617. -/
theorem two_point_kernel (g u : ℝ) (hg : 39 < g ^ 2) (hu : u ^ 2 ≤ 1 / 4) :
    let y := g ^ 2
    let A := y + 1 / 4 - u ^ 2
    let B := y + 90.25 - u ^ 2
    let c := 2 * g * u
    let K := 90 * ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re
    0 < K ∧ (y ≤ 196 → (0.00617 : ℝ) / 4 < K) := by
  intro y A B c K
  have hy : 39 < y := hg
  have hlA : y ≤ A := by dsimp [A]; linarith only [hu]
  have hlB : y + 90 ≤ B := by dsimp [B]; linarith only [hu]
  have hpA : 0 < A := by linarith only [hlA, hy]
  have hpB : 0 < B := by linarith only [hlB, hy]
  have hc : c ^ 2 ≤ y := by
    dsimp [c, y]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg g)]
  have hab : 129 * c ^ 2 ≤ A * B := by
    have := mul_le_mul_of_nonneg_right (show (129 : ℝ) ≤ B by linarith only [hlB, hy]) hpA.le
    nlinarith only [this, hc, hlA]
  have hac : 39 * c ^ 2 ≤ A ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (hy.le.trans hlA) hpA.le, hc, hlA]
  have hbc : 360 * c ^ 2 ≤ B ^ 2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ y + 90 by linarith only [hy]) hlB 2
    nlinarith only [hs, sq_nonneg (y - 90), hc]
  have h := rational_lower hpA hpB hab hac hbc
  have hb : 90 * ((0.964 : ℝ) / (A * B)) ≤ K := by
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨lt_of_lt_of_le (by positivity) hb, ?_⟩
  intro h196
  have huA : A ≤ 196.25 := by dsimp [A]; linarith only [h196, sq_nonneg u]
  have huB : B ≤ 286.25 := by dsimp [B]; linarith only [h196, sq_nonneg u]
  have huAB := mul_le_mul huA huB hpB.le (by norm_num)
  calc
    (0.00617 : ℝ) / 4 < 90 * (0.964 / (196.25 * 286.25)) := by norm_num
    _ ≤ 90 * (0.964 / (A * B)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hpA hpB) huAB) (by norm_num)
    _ ≤ K := hb

/-- The difference of the two real xi kernels, in their complex-coordinate form. -/
theorem complex_kernel (s : ℂ) (hu : (s.re - 1/2)^2 ≤ 1/4) (hg : 39 < s.im^2) :
    let D := ((1:ℂ)/((0.25:ℂ)-(s-1/2)^2) - (1:ℂ)/((90.25:ℂ)-(s-1/2)^2)).re
    0 < D ∧ (s.im^2 ≤ 196 → (0.00617:ℝ)/4 < D) := by
  let u := 1/2 - s.re
  let A := s.im^2 + 1/4 - u^2
  let B := s.im^2 + 90.25 - u^2
  let c := 2 * s.im * u
  let z : ℂ := ⟨A, c⟩
  let w : ℂ := ⟨B, c⟩
  have hu' : u^2 ≤ 1/4 := by dsimp [u]; nlinarith only [hu]
  have hz : z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    change A = 0 at hh
    dsimp [A] at hh
    linarith only [hg, hu', hh]
  have hw : w ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    change B = 0 at hh
    dsimp [B] at hh
    linarith only [hg, hu', hh]
  have heqz : (0.25:ℂ)-(s-1/2)^2=z := by
    apply Complex.ext <;>
      norm_num [z,A,c,u, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have heqw : (90.25:ℂ)-(s-1/2)^2=w := by
    apply Complex.ext <;>
      norm_num [w,B,c,u, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hdiff : w-z=90 := by
    apply Complex.ext <;> norm_num [w,z,A,B] <;> ring
  have hid : 1/z - 1/w = (90:ℂ) * (z⁻¹*w⁻¹) := by
    rw [div_sub_div _ _ hz hw, one_mul, mul_one, hdiff, div_eq_mul_inv, mul_inv_rev]
    ring
  have hre : (1/z - 1/w).re = 90 * (z⁻¹*w⁻¹).re := by rw [hid]; norm_num [Complex.mul_re]
  dsimp only
  rw [heqz,heqw,hre]
  exact two_point_kernel s.im u hg hu'

end LowZeroKernelNumerics

end
end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private theorem xi_of_critical (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (h : riemannZeta s = 0) : riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at h₀
  have h1 : s ≠ 1 := by rintro rfl; simp at h₁
  rw [riemannZeta_def_of_ne_zero h0] at h
  have hΛ := (div_eq_zero_iff.mp h).resolve_right (Gammaℝ_ne_zero_of_re_pos h₀)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]

private theorem normalized_re (z : XiZeros) : (z.1.re - 1/2)^2 ≤ 1/4 := by
  obtain ⟨ha,hb⟩ := riemannXi_zero_re_mem z.2
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hb.le)]

/-- Every nontrivial zeta zero of ordinate at most 14 in magnitude is on the
    critical line. The proof uses two unconditional real evaluations of xi. -/
theorem re_eq_half_of_im_sq_le_196_of_gap
    (small : 2 * xiConst - (deriv riemannXi (10 : ℂ) / riemannXi 10).re / 9.5 < 0.00617)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hy : s.im^2 ≤ 196) : s.re = 1/2 := by
  classical
  by_contra hoff
  have hξ := xi_of_critical s h₀ h₁ hz
  have hξc : riemannXi (starRingEnd ℂ s) = 0 := by
    apply xi_of_critical _ (by simpa using h₀) (by simpa using h₁)
    rw [riemannZeta_conj, hz, map_zero]
  let a : XiZeros := ⟨s, hξ⟩
  let b : XiZeros := ⟨starRingEnd ℂ s, hξc⟩
  let c : XiZeros := ⟨1-s, by rw [riemannXi_one_sub, hξ]⟩
  let d : XiZeros := ⟨1-starRingEnd ℂ s, by rw [riemannXi_one_sub, hξc]⟩
  have hn : s.im ≠ 0 := by
    intro h
    have := xi_im_sq_gt_39 hξ
    rw [h] at this; norm_num at this
  have hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    repeat' constructor
    all_goals
      intro h
      have hr := congrArg (fun z : XiZeros => z.1.re) h
      have hi := congrArg (fun z : XiZeros => z.1.im) h
      dsimp [a,b,c,d] at hr hi
      first | exact hn (by linarith only [hi]) | exact hoff (by linarith only [hr])
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hdistinct
  let F : Finset XiZeros := {a,b,c,d}
  have hpos (z : XiZeros) : 0 < gapKernel z.1 :=
    (LowZeroKernelNumerics.complex_kernel z.1 (normalized_re z) (xi_im_sq_gt_39 z.2)).1
  have hcap (z : XiZeros) (hzF : z ∈ F) : z.val.im^2 ≤ 196 := by
    simp [F] at hzF
    rcases hzF with rfl | rfl | rfl | rfl <;> simpa [a,b,c,d] using hy
  have lower : ∑ z ∈ F, (0.00617 : ℝ)/4 ≤
      ∑ z ∈ F, (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1 := by
    apply Finset.sum_le_sum
    intro z hzF
    apply le_trans ((LowZeroKernelNumerics.complex_kernel z.1
      (normalized_re z) (xi_im_sq_gt_39 z.2)).2 (hcap z hzF)).le
    exact le_mul_of_one_le_left (hpos z).le (by exact_mod_cast mult_pos z)
  have upper := sum_le_hasSum F (f := fun z : XiZeros =>
      (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1)
    (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hpos z).le) gap_sum
  have hcalc : ∑ z ∈ F, (0.00617 : ℝ)/4 = 0.00617 := by
    simp [F,hab,hac,had,hbc,hbd,hcd]; norm_num
  rw [hcalc] at lower
  linarith only [lower.trans upper, small]

end MertensLowZero

end

section

namespace MertensLowZero

open Real Finset Filter
open scoped Topology
namespace RealMoments

/- Harmonic trapezoid enclosure adapted from SmallRangeInputs.MertensGamma,
   Conjectures.Goldbach.MertensSmallRangeCert (Severin189, PR 4835).
   Only the elementary enclosure is needed; truncation at 32 suffices here. -/
private noncomputable def lower (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1 / 2) / n

private noncomputable def upper (n : ℕ) : ℝ :=
  lower n + (1 / 8) * ((1 : ℝ) / n) ^ 2

private lemma log_trapezoid (x : ℝ) (hx : 0 < x) :
    (1 / 2) / x + (1 / 2) / (x+1) - (1 / 8) * ((1/x)^2 - (1/(x+1))^2) ≤
      Real.log ((x+1)/x) ∧
    Real.log ((x+1)/x) ≤ (1 / 2) / x + (1 / 2) / (x+1) := by
  let t : ℝ := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  have hL := Real.sum_range_le_log_div ht hs 1
  have hU := Real.log_div_le_sum_range_add ht hs 0
  rw [hid] at hL hU
  simp at hL hU
  have htpos : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+t by linarith)]
  have hid' : t/(1-t^2) = ((1/2)/x + (1/2)/(x+1))/2 := by
    apply (div_eq_iff htpos.ne').2
    dsimp [t]
    field_simp
    ring
  constructor
  · apply le_trans (b := 2*t)
    · dsimp [t]
      field_simp
      nlinarith
    · linarith only [hL]
  · rw [hid'] at hU
    linarith only [hU]

private lemma steps (n : ℕ) (hn : 0 < n) :
    lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := log_trapezoid (n : ℝ) hnR
  rw [Real.log_div (by positivity) hnR.ne'] at h₁ h₂
  simp only [upper, lower, harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem enclosure (N : ℕ) (hN : 0 < N) :
    lower N ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper N := by
  have hL : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - (1/2)/n) _ _
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  have hU : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => lower n + 1/8*((1:ℝ)/n)^2) _ _
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hL.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1/8 : ℝ))
  have hb : ∀ k, N ≤ k → lower N ≤ lower k ∧ upper k ≤ upper N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      have h := steps k (hN.trans_le hk)
      exact ⟨ih.1.trans h.1, h.2.trans ih.2⟩
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).1
  · apply le_of_tendsto hU
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).2

private theorem gamma_hi : eulerMascheroniConstant < 0.57726 := by
  have he := (enclosure 32 (by decide)).2
  have hr : harmonic 32 ≤ (4058496 / 1000000 : ℚ) := by rw [harmonic]; decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hh
  have hl : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  norm_num only [lower, upper, Nat.cast_ofNat] at he
  rw [hl] at he
  linarith only [he, hh, Real.log_two_gt_d9]

private theorem log_pi_lo : (1.14467 : ℝ) < log π := by
  have h1 : (1 - 1/(102/100:ℝ)) ≤ Real.log (102/100) := by
    simpa using Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 102/100 by norm_num)
  have h2 : (2:ℝ)^33 * (102/100) ≤ Real.pi ^ 20 :=
    (by norm_num : (2:ℝ)^33 * (102/100) ≤ (3.1415:ℝ)^20).trans
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 20)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith only [h1,h3,Real.log_two_gt_d9]

private theorem log_pi_hi : log π < (1.145 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1022/1000 by norm_num)
  have h2 : Real.pi ^ 20 ≤ (2:ℝ)^33 * (1022/1000) :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 20).trans (by norm_num)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith only [h1,h3,Real.log_two_lt_d9]

open ArithmeticFunction in
private theorem zeta10_lo : -(0.00075 : ℝ) ≤ (deriv riemannZeta 10 / riemannZeta 10).re := by
  have h10 : 1 < (10 : ℂ).re := by norm_num
  have h := LSeriesSummable_vonMangoldt h10
  have hh := Complex.hasSum_re h.hasSum
  change HasSum _ ((LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) 10).re) at hh
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div h10, neg_div, Complex.neg_re] at hh
  let f (n : ℕ) : ℝ := vonMangoldt n / (n : ℝ)^10
  have hR : HasSum f (-(deriv riemannZeta 10 / riemannZeta 10).re) := by
    convert hh using 1
    funext n
    rw [LSeries.term_of_ne_zero' (by norm_num : (10:ℂ) ≠ 0)]
    change _ = ((vonMangoldt n : ℂ) / (n:ℂ)^((10:ℕ):ℂ)).re
    rw [Complex.cpow_natCast]
    have e : ((f n : ℝ) : ℂ) = (vonMangoldt n : ℂ) / (n:ℂ)^(10:ℕ) := by simp [f]
    exact congrArg Complex.re e
  let g (n : ℕ) : ℝ := ((1/(5:ℝ)^7) * (1/(n:ℝ)^2) +
    (if n=2 then 0.7/(2:ℝ)^10 else 0)) + (if n=3 then 2/(3:ℝ)^10 else 0) +
    (if n=4 then 4/(4:ℝ)^10 else 0)
  have hg := (((hasSum_zeta_two.mul_left (1/(5:ℝ)^7)).add
    (hasSum_ite_eq (2:ℕ) (0.7/(2:ℝ)^10))).add (hasSum_ite_eq (3:ℕ) (2/(3:ℝ)^10))).add
    (hasSum_ite_eq (4:ℕ) (4/(4:ℝ)^10))
  have hpoint (n : ℕ) : f n ≤ g n := by
    have hΛ := vonMangoldt_le_log (n:=n)
    by_cases ha : n ≤ 4
    · interval_cases n <;> norm_num [f,g,vonMangoldt_apply_prime Nat.prime_two] at * <;>
        first | linarith only [Real.log_two_lt_d9]
              | linarith only [hΛ, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
              | linarith only [hΛ, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have hn : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have hp : 0 < (n:ℝ) := by linarith
    have hΛn : vonMangoldt n ≤ n := by linarith [Real.log_le_sub_one_of_pos hp]
    simp only [g, if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), add_zero]
    unfold f
    calc
      _ ≤ (n:ℝ) / (n:ℝ)^10 := div_le_div_of_nonneg_right hΛn (by positivity)
      _ = (1/(n:ℝ)^7) * (1/(n:ℝ)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) hn 7)) (by positivity)
  have hg' : HasSum g ((1/(5:ℝ)^7)*(π^2/6) + 0.7/(2:ℝ)^10 + 2/(3:ℝ)^10 + 4/(4:ℝ)^10) := hg
  have hh' := hR.summable.tsum_le_tsum hpoint hg'.summable
  rw [hR.tsum_eq,hg'.tsum_eq] at hh'
  have hπ : π^2 ≤ (3.1416:ℝ)^2 := pow_le_pow_left₀ pi_pos.le Real.pi_lt_d4.le 2
  linarith only [hh',hπ]

end RealMoments

theorem twice_xiConst_strong_lt : 2 * SchoenfeldRH.xiConst < 0.0463 := by
  have h4 : log (4 * π) = 2 * log 2 + log π := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold SchoenfeldRH.xiConst
  linarith only [RealMoments.gamma_hi, RealMoments.log_pi_lo, Real.log_two_gt_d9, h4]

theorem twice_xiConst_lt : 2 * SchoenfeldRH.xiConst < 0.046716 :=
  twice_xiConst_strong_lt.trans (by norm_num)

theorem xi10_strong_gt : (0.0411:ℝ) <
    (deriv Complex.riemannXi (10:ℂ) / Complex.riemannXi 10).re / (9.5:ℝ) := by
  have h := congrArg Complex.re (SchoenfeldRH.logDeriv_riemannZeta_eq
    (s:=10) (by norm_num))
  have hψ : Complex.digamma 5 = ((25/12 : ℝ) - Real.eulerMascheroniConstant : ℂ) := by
    convert Complex.digamma_nat_add_one 4 using 1 <;>
      norm_num [harmonic,Finset.sum_range_succ]
  norm_num [hψ, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re] at h
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 9.5)).2
  have hxi : (deriv Complex.riemannXi 10 / Complex.riemannXi 10).re =
      (deriv riemannZeta 10 / riemannZeta 10).re + 1/10 + 1/9 - Real.log Real.pi/2 +
      (25/12 - Real.eulerMascheroniConstant)/2 := by linarith only [h]
  rw [hxi]
  linarith only [RealMoments.gamma_hi, RealMoments.log_pi_hi, RealMoments.zeta10_lo]

theorem xi10_gt : (0.04065:ℝ) <
    (deriv Complex.riemannXi (10:ℂ) / Complex.riemannXi 10).re / (9.5:ℝ) :=
  (by norm_num : (0.04065 : ℝ) < 0.0411).trans xi10_strong_gt

end MertensLowZero

end

section

namespace MertensLowZero

/-- Every nontrivial zeta zero with |Im s| ≤ 14 is on the critical line. -/
theorem re_eq_half_of_im_sq_le_196 {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hy : s.im^2 ≤ 196) : s.re = 1/2 := by
  apply re_eq_half_of_im_sq_le_196_of_gap _ h₀ h₁ hz hy
  linarith only [twice_xiConst_lt, xi10_gt]

end MertensLowZero

end

section

namespace MertensStechkin

open Complex SchoenfeldRH

/-- A numerically specified classical zero-free region for all nontrivial zeros.
Finite low ordinates use the separately proved height-14 result. -/
theorem zeta_region_ten {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hz : riemannZeta z = 0) :
    z.re ≤ 1-1/(10*Real.log (|z.im|+2)) := by
  have he := (XiZetaOrder.zero_iff riemannXi
    (fun _ a b => riemannXi_eq_mul_completedRiemannZeta a b) z ⟨h0,h1⟩).mp hz
  have hl : 1/2 ≤ Real.log (|z.im|+2) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show 2 ≤ |z.im|+2 by linarith [abs_nonneg z.im])
    linarith [Real.log_two_gt_d9]
  have hsmall : (1/2:ℝ) ≤ 1-1/(10*Real.log (|z.im|+2)) := by
    have h' : 1/(10*Real.log (|z.im|+2)) ≤ 1/2 := by
      apply (div_le_iff₀ (by linarith : 0<10*Real.log (|z.im|+2))).2
      linarith
    linarith
  by_cases hb : z.re ≤ 1/2
  · exact hb.trans hsmall
  have ht : 14 ≤ |z.im| := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hh.le 2
    rw [sq_abs] at hsq
    have hb' := MertensLowZero.re_eq_half_of_im_sq_le_196 h0 h1 hz
      (by norm_num at hsq; linarith)
    exact hb hb'.le
  have near := degree_four_region (ρ := z) (fun {s} hs hs' => by
      have hsmall' := difference_at_zero hs (le_trans hs' (by norm_num))
        (shift_id hs).1 weight_pos.le
      exact hsmall') (fun {s y} hs hs' hy => by
        have hshift := shift_id hs
        have hτ : shift s ≤ 3 := by
          by_contra! hn
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2
          nlinarith only [hsq,hshift.2.1, mul_nonneg (sub_nonneg.mpr hn.le)
            (show 0 ≤ shift s+2 by linarith [hshift.1])]
        exact completion_difference hs.le (le_trans hs' (by norm_num)) hshift.1.le hτ
          weight_pos.le weight_bounds.2 hy) he (lt_of_not_ge hb) ht
  have ht0 : 0 < |z.im| := by linarith
  have hlog : 0 < Real.log |z.im| := Real.log_pos (by linarith)
  have hinc := Real.log_le_log ht0 (show |z.im| ≤ |z.im|+2 by linarith)
  exact near.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<10*Real.log |z.im|)
      (mul_le_mul_of_nonneg_left hinc (by norm_num))) 1)
end MertensStechkin
end

section

namespace MertensStechkin

open Complex Real SchoenfeldRH

private theorem log_two_pi_lower : (1.835:ℝ) ≤ Real.log (2*Real.pi) := by
  have hπ : (2:ℝ)*3*(157/150) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)*3*(157/150)) hπ
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  have hδ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<157/150)
  norm_num at hδ
  linarith only [h,hδ,Real.log_two_gt_d9,Real.log_three_gt_d9]

private theorem weight_sharp_lower : (0.447:ℝ) ≤ weight := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)
  have hu : Real.sqrt 5 ≤ 2.237 := by nlinarith only [hs,sq_nonneg (Real.sqrt 5-2.237)]
  unfold weight
  exact (le_div_iff₀ hp).mpr (by linarith only [hu])

/-- The degree-four polynomial isolates the nearest off-line zero after the
    Stechkin difference. The two analytic bounds appear explicitly here. -/
private theorem degree_four_offset
    (hreal : ∀ {s : ℝ}, 1<s → s≤4/3 → contrast s 0 ≤ 1/(s-1)-1/5)
    (hcomp : ∀ {s t : ℝ}, 1<s → s≤4/3 → 14≤|t| →
      completion s t - weight * completion (shift s) t ≤
        (1-weight)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2)
    {ρ : ℂ} (hz : riemannXi ρ = 0) (hb : 1/2 < ρ.re) (ht : 14 ≤ |ρ.im|) :
    ρ.re ≤ 1-1/(9.7*(Real.log |ρ.im|-1.43)) := by
  let t := ρ.im
  let L := Real.log |t|-1.43
  have htab : 0 < |t| := by change 14 ≤ |t| at ht; linarith
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<12) (show (12:ℝ)≤|t| by linarith only [ht])
    rw [show (12:ℝ)=3*2^2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp only [L]
    linarith only [h,Real.log_two_gt_d9,Real.log_three_gt_d9]
  have hL : 0 < L := by linarith
  let s := 1+1/(3*L)
  have hs : 1<s := by
    have hd : 0<1/(3*L) := by positivity
    dsimp only [s]; linarith
  have hs' : s≤4/3 := by
    have h' : 1/(3*L) ≤ 1/3 := by
      apply (div_le_div_iff₀ (by positivity : 0<3*L) (by norm_num : (0:ℝ)<3)).2
      linarith
    dsimp only [s]; linarith
  have hshift := shift_id hs
  have hst : s ≤ shift s := by
    by_contra! hh
    have hsq := mul_self_le_mul_self (by linarith [hshift.1] : 0 ≤ shift s) hh.le
    nlinarith only [hsq,hshift.1,hshift.2.1]
  have hw := weight_bounds
  have hlower : 0 ≤ 1-weight := by linarith
  have hc (k : ℝ) (hk : 1 ≤ k) :
      completion s (k*t)-weight*completion (shift s) (k*t) ≤
        (1-weight)*(L+Real.log k-0.405)/2+18/(k*14)^2 := by
    have hkp : 0 < k := by linarith
    have habs : |k*t|=k*|t| := by rw [abs_mul,abs_of_pos hkp]
    have h14 : 14 ≤ |k*t| := by
      rw [habs]; exact ht.trans (le_mul_of_one_le_left htab.le hk)
    have hlog : Real.log (|k*t|/(2*Real.pi)) ≤ L+Real.log k-0.405 := by
      rw [Real.log_div (by positivity : |k*t|≠0) (by positivity), habs, Real.log_mul hkp.ne' htab.ne']
      dsimp only [L]
      linarith only [log_two_pi_lower]
    have hsq : (k*14)^2 ≤ (k*t)^2 := by
      have := pow_le_pow_left₀ (by positivity : 0≤k*14)
        (mul_le_mul_of_nonneg_left ht hkp.le) 2
      simpa only [mul_pow,sq_abs] using this
    calc _ ≤ _ := hcomp hs hs' h14
         _ ≤ _ := add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hlower) (by norm_num))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
  have h1 := hc 1 (by norm_num)
  norm_num only [one_mul, Real.log_one, add_zero] at h1
  have hi := isolate_contrast hs hz hb
  change contrast s t + 1/(s-ρ.re) ≤ completion s t - weight*completion (shift s) t at hi
  have h1' := hi.trans h1
  have h2 := (contrast_bound hs (2*t)).trans (hc 2 (by norm_num))
  have h3 := (contrast_bound hs (3*t)).trans (hc 3 (by norm_num))
  have h4 := (contrast_bound hs (4*t)).trans (hc 4 (by norm_num))
  have h0 := hreal hs hs'
  have hpos : 0 ≤ weighted (contrast s) t :=
    contrast_nonneg hs hst (by linarith : weight≤1) t
  unfold weighted at hpos
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    simpa only [Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num] using Real.log_pow (2:ℝ) 2
  have hoff : 49*Real.log 2+20*Real.log 3+4*Real.log 4 ≤ 153*0.405 := by
    linarith only [hlog4,Real.log_two_lt_d9,Real.log_three_lt_d9]
  have hoff' := mul_le_mul_of_nonneg_left hoff hlower
  have hmain : 80*(1/(s-ρ.re)) ≤ 47*(1/(s-1)) +
      153/2*((1-weight)*L) := by
    linarith only [hpos,h0,h1',h2,h3,h4,hoff']
  have hinv : 1/(s-1)=3*L := by dsimp [s]; field_simp <;> ring
  rw [hinv] at hmain
  have hwl := mul_le_mul_of_nonneg_right weight_sharp_lower hL.le
  have hden : 0<s-ρ.re := by linarith only [hs,(SchoenfeldRH.riemannXi_zero_re_mem hz).2]
  have hfinal : 80/(s-ρ.re) ≤ 183.3045 * L := by
    rw [show 80/(s-ρ.re) = 80*(1/(s-ρ.re)) by ring]
    nlinarith only [hmain,hwl]
  have hmul := (div_le_iff₀ hden).mp hfinal
  have hprod : (s-1)*L = 1/3 := by dsimp [s]; field_simp <;> ring
  have hu : 1/(9.7*L) ≤ 1-ρ.re := by
    apply (div_le_iff₀ (by positivity : 0<9.7*L)).2
    nlinarith only [hmul,hprod]
  change ρ.re ≤ 1 - 1/(9.7*L)
  linarith only [hu]


/-- Global zero-free region retaining the four frequency offsets. The floor covers
zeros on the critical line, including the certified low-ordinate interval. -/
theorem zeta_region_offset {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hz : riemannZeta z = 0) :
    z.re ≤ 1 - 1 / max 2 ((9.7:ℝ)*(Real.log |z.im|-1.43)) := by
  have he := (XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) z ⟨h0,h1⟩).mp hz
  by_cases hb : z.re ≤ 1/2
  · have hd := le_max_left (2:ℝ) (9.7*(Real.log |z.im|-1.43))
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hd
    linarith only [hb,h]
  have ht : 14 ≤ |z.im| := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hh.le 2
    rw [sq_abs] at hsq
    have hb' := MertensLowZero.re_eq_half_of_im_sq_le_196 h0 h1 hz
      (by norm_num at hsq; linarith)
    exact hb hb'.le
  have near := degree_four_offset (ρ := z) (fun {s} hs hs' => by
      have hsmall' := difference_at_zero hs (le_trans hs' (by norm_num))
        (shift_id hs).1 weight_pos.le
      exact hsmall') (fun {s y} hs hs' hy => by
        have hshift := shift_id hs
        have hτ : shift s ≤ 3 := by
          by_contra! hn
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2
          nlinarith only [hsq,hshift.2.1, mul_nonneg (sub_nonneg.mpr hn.le)
            (show 0 ≤ shift s+2 by linarith [hshift.1])]
        exact completion_difference hs.le (le_trans hs' (by norm_num)) hshift.1.le hτ
          weight_pos.le weight_bounds.2 hy) he (lt_of_not_ge hb) ht
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<12) (show (12:ℝ)≤|z.im| by linarith only [ht])
  rw [show (12:ℝ)=3*2^2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have hp : 0 < (9.7:ℝ)*(Real.log |z.im|-1.43) := by linarith only [hu,Real.log_two_gt_d9,Real.log_three_gt_d9]
  exact near.trans (sub_le_sub_left (one_div_le_one_div_of_le hp (le_max_right _ _)) 1)

end MertensStechkin
end

section

namespace MertensCountedBand

open Real

private theorem subLog_upper (r : ℕ) (hr : r<8) :
    log ((9+(r:ℝ))/8) ≤ (subLogMilli r:ℝ)/1000 := by
  let t : ℝ := (subLogMilli r:ℝ)/1000
  have hpos : 0 < (9+(r:ℝ))/8 := by positivity
  apply (log_le_iff_le_exp hpos).2
  apply le_trans _ (sum_le_exp_of_nonneg (show 0 ≤ t by dsimp [t]; positivity) 7)
  dsimp [t]
  interval_cases r <;> norm_num [subLogMilli,Finset.sum_range_succ,Nat.factorial]

theorem log_upper_le (n : ℕ) : log (upper n) ≤ logCap n := by
  have hr := subLog_upper (Nat.mod n 8) (Nat.mod_lt _ (by decide))
  have hid : upper n = (2:ℝ)^(n/8)*((9+(Nat.mod n 8:ℕ))/8) := by rw [upper_eq]; ring
  rw [hid,log_mul (by positivity) (by positivity),log_pow,logCap_eq]
  have hlog := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.693148 by linarith only [log_two_lt_d9]) (Nat.cast_nonneg (n/8) (α:=ℝ))
  linarith only [hlog,hr]

private theorem positive_upper (n : ℕ) : 0 < upper n := by rw [upper_eq]; positivity

private theorem positive_den (n : ℕ) : 0 < den n := by
  rw [den_eq,logCap_eq]
  have hu := positive_upper n
  positivity

private theorem step_height (n : ℕ) {y : ℝ} (hy : |y| ≤ upper n) :
    10*log (|y|+2) ≤ den n := by
  let G := upper n
  have hp : 0 < G := positive_upper n
  have hlog := log_le_log (show 0 < |y|+2 by positivity) (show |y|+2 ≤ G+2 by
    change |y|+2 ≤ upper n+2; linarith)
  have he : G+2 = G*(1+2/G) := by field_simp
  rw [he,log_mul hp.ne' (by positivity)] at hlog
  have haux := log_le_sub_one_of_pos (show 0<1+2/G by positivity)
  rw [den_eq]
  change 10*log (|y|+2) ≤ 10*(logCap n+2/G)
  have hcap : log G ≤ logCap n := log_upper_le n
  linarith only [hlog,hcap,haux]

private theorem residual_nonneg (n : ℕ) : 0 ≤ 2200/den n-0.693148*(bandK n:ℝ) := by
  have hd := positive_den n
  have hdq : 0 < denQ n := (Rat.cast_pos (K:=ℝ)).mp hd
  have hn : (bandK n:ℚ) ≤ (2200:ℚ)/(693148/1000000*denQ n) :=
    Nat.floor_le (by positivity)
  have hq := (Rat.cast_le (K:=ℝ)).mpr hn
  push_cast at hq
  change (bandK n:ℝ) ≤ 2200/(693148/1000000 * den n) at hq
  have hh := (le_div_iff₀ (by positivity : 0<693148/1000000*den n)).mp hq
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hd).2
  linarith only [hh]

theorem off_weight_bound {x : ℝ} (hx : 0<x) (hL : 2200≤log x)
    {z : ℂ} (n : ℕ) (hγ : |z.im| ≤ upper n)
    (hstrip : z.re ≤ 1-1/(10*log (|z.im|+2))) :
    x^(z.re-1) ≤ offWeight n := by
  let c : ℝ := 0.693148
  let k := bandK n
  let s := 2200/den n-c*(k:ℝ)
  have hs : 0 ≤ s := residual_nonneg n
  have hD := positive_den n
  have hlogpos : 0 < 10*log (|z.im|+2) := by
    apply mul_pos (by norm_num) (log_pos (by linarith [abs_nonneg z.im]))
  have hh := one_div_le_one_div_of_le hlogpos (step_height n hγ)
  have hz := mul_le_mul_of_nonneg_right (hstrip.trans (sub_le_sub_left hh 1))
    (show 0 ≤ log x by linarith)
  have hl := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hD.le)
  have hL' : log x*(z.re-1) ≤ -(2200/den n) := by
    rw [one_div] at hz
    rw [div_eq_mul_inv]
    linarith only [hz,hl]
  have hk : (2:ℝ)^k ≤ exp (c*(k:ℝ)) := by
    rw [mul_comm, exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact (log_le_iff_le_exp (by norm_num : 0<(2:ℝ))).mp
      (by dsimp [c]; linarith only [log_two_lt_d9])
  have h1 : 0 ≤ 1+s/4 := by linarith
  have ht := pow_le_pow_left₀ h1 (by linarith only [add_one_le_exp (s/4)] : 1+s/4 ≤ exp (s/4)) 4
  have h4 : exp (s/4)^4 = exp s := by rw [←exp_nat_mul]; congr 1; push_cast; ring
  rw [h4] at ht
  have he := mul_le_mul hk ht (pow_nonneg h1 _) (exp_pos _).le
  rw [← exp_add,show c*(k:ℝ)+s=2200/den n by dsimp [s]; ring] at he
  rw [rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hL').trans
  rw [exp_neg, offWeight_eq]
  change (exp (2200/den n))⁻¹ ≤ 1/((2:ℝ)^k*(1+s/4)^4)
  rw [←one_div]
  apply one_div_le_one_div_of_le _ he
  exact mul_pos (by positivity) (pow_pos (by linarith) _)

theorem on_weight_bound {x : ℝ} (hx : 0<x) (hL : 2200≤log x)
    {b : ℝ} (hb : b ≤ 1/2) : x^(b-1) ≤ onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg, show 1000*log 2=(1000:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

end MertensCountedBand

end

section

section
namespace MertensCountedBand

/-- A partition by ordinate windows (g,G], including both boundary cases.
The cut points may have arbitrary positive unequal spacing. -/
theorem sum_bands (Z : Finset ℂ) (cut : ℕ → ℝ) (f : ℂ → ℝ) (budget : ℕ → ℝ)
    (hlo : ∀ z ∈ Z, cut 16 < |z.im|) (hhi : ∀ z ∈ Z, |z.im| ≤ cut 800)
    (hmono : ∀ n ∈ Finset.Ico 16 800, cut n ≤ cut (n+1))
    (hband : ∀ n ∈ Finset.Ico 16 800,
      ∑ z ∈ Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)), f z ≤ budget n) :
    (∑ z ∈ Z, f z) ≤ ∑ n ∈ Finset.Ico 16 800, budget n := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ cut j)
  let S := fun j : ℕ => ∑ z ∈ P j, f z
  have h0 : S 16 = 0 := by
    have h : P 16 = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz => not_le_of_gt (hlo z hz))
    simp [S,h]
  have ht : P 800 = Z := Finset.filter_eq_self.mpr hhi
  have hstep (n : ℕ) (hn : n ∈ Finset.Ico 16 800) : S (n+1)-S n ≤ budget n := by
    have incl : P n ⊆ P (n+1) := by
      intro z hz
      obtain ⟨hzZ,ha⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,ha.trans (hmono n hn)⟩
    have he : P (n+1) \ P n = Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)) := by
      ext z
      simp only [P,Finset.mem_sdiff,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz,hb⟩,ha⟩
        exact ⟨hz,lt_of_not_ge (fun hg => ha ⟨hz,hg⟩),hb⟩
      · rintro ⟨hz,ha,hb⟩
        exact ⟨⟨hz,hb⟩,fun hh => (not_le_of_gt ha) hh.2⟩
    have hs := Finset.sum_sdiff (f:=f) incl
    rw [he] at hs
    dsimp [S]
    linarith only [hs,hband n hn]
  have htel : ∑ j ∈ Finset.Ico 16 800, (S (j+1)-S j) = S 800-S 16 := by
    rw [Finset.sum_Ico_eq_sub _ (by decide),Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have h := Finset.sum_le_sum hstep
  rw [htel,h0,sub_zero] at h
  simpa only [S,ht] using h

end MertensCountedBand

end
end

section
section
namespace MertensCountedBand
open Real

private theorem log_two_pi_ge : (1.8 : ℝ) ≤ log (2*π) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  have hexp : exp (1.8:ℝ) ≤ 6.28 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num)
    calc exp (1.8:ℝ)^5 = exp (9:ℝ) := by rw [←exp_nat_mul]; norm_num
         _ = exp 1^9 := by norm_num
         _ ≤ (2.72:ℝ)^9 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
         _ ≤ 6.28^5 := by norm_num
  linarith only [hexp, pi_gt_d2]

/-- The max includes the small bins below 2π where the main term of the
zero count decreases. -/
theorem rational_count_cap {g G ell : ℝ} (hg : 0 < g) (hG : g ≤ G)
    (hl : log G ≤ ell) :
    (2*((G-g)/(2*π)*log (G/(2*π))+0.2*(log g+log G)+10))/g^2 ≤
      (((G-g)*max 0 (ell-1.8))/3.14 + 0.8*ell+20)/g^2 := by
  have hGp : 0 < G := hg.trans_le hG
  have hπ : 0 < π := pi_pos
  have hlg := (log_le_log hg hG).trans hl
  have hlog : log (G/(2*π)) ≤ max 0 (ell-1.8) := by
    rw [Real.log_div hGp.ne' (by positivity)]
    exact (sub_le_sub hl log_two_pi_ge).trans (le_max_right ..)
  have hquot : (G-g)/π ≤ (G-g)/3.14 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hG) (by norm_num) pi_gt_d2.le
  have hpart : 2*((G-g)/(2*π)*log (G/(2*π))) ≤ (G-g)*max 0 (ell-1.8)/3.14 := by
    calc _ = (G-g)/π*log (G/(2*π)) := by field_simp
         _ ≤ (G-g)/π * max 0 (ell-1.8) :=
           mul_le_mul_of_nonneg_left hlog (div_nonneg (sub_nonneg.mpr hG) hπ.le)
         _ ≤ (G-g)/3.14 * max 0 (ell-1.8) :=
           mul_le_mul_of_nonneg_right hquot (le_max_left ..)
         _ = _ := by ring
  apply div_le_div_of_nonneg_right _ (sq_nonneg g)
  linarith only [hpart,hl,hlg]

end MertensCountedBand
end
end

section

namespace MertensCountedBand
open Finset Real

/-- Number of zeros in a positive-ordinate band, with their full multiplicities.
Both endpoint errors from the accepted Rosser bound are retained. -/
theorem positive_band_count {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im ≤ b ∧ riemannZeta z = 0) :
    (∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      (b-a)/(2*π)*log (b/(2*π)) + 0.2*(log a+log b) + 10 := by
  classical
  obtain ⟨A,hA,ea⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit a ha
  obtain ⟨B,hB,eb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit b (ha.trans hab)
  have hsep : Disjoint F A := Finset.disjoint_left.mpr (fun {z} hf' ha' =>
    (not_lt_of_ge ((hA z).mp ha').2.2.2.1) (hf z hf').2.2.1)
  have hsub : F∪A ⊆ B := by
    intro z hz
    rw [hB]
    rcases Finset.mem_union.mp hz with hzF|hzA
    · obtain ⟨h0,h1,hi,hj,hz⟩ := hf z hzF
      exact ⟨h0,h1,by linarith,hj,hz⟩
    · obtain ⟨h0,h1,hi,hj,hz⟩ := (hA z).mp hzA
      exact ⟨h0,h1,hi,hj.trans hab,hz⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z:ℂ =>
    (analyticOrderNatAt riemannZeta z : ℝ)) hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_union hsep] at hsum
  push_cast at ea eb
  have h0 : 0 < a := by linarith
  have h1 : 0 < b := h0.trans_le hab
  let d := 2*π
  have hd : 0 < d := by dsimp [d]; positivity
  have ha' : a/(d*exp 1) = (a/d)/(exp 1) := by ring
  have hb' : b/(d*exp 1) = (b/d)/(exp 1) := by ring
  have hlog := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos h1 h0)) h0.le
  rw [log_div h1.ne' h0.ne'] at hlog
  have hmult : a*(b/a-1) = b-a := by field_simp
  rw [hmult] at hlog
  have hdiff :
      b/d*log (b/(d*exp 1)) - a/d*log (a/(d*exp 1)) ≤ (b-a)/d * log (b/d) := by
    rw [ha', hb', log_div (div_pos h1 hd).ne' (exp_pos _).ne',
      log_div (div_pos h0 hd).ne' (exp_pos _).ne', log_exp,
      log_div h0.ne' hd.ne',log_div h1.ne' hd.ne']
    apply le_of_mul_le_mul_left (a:=d) _ hd
    field_simp [hd.ne']
    linarith only [hlog]
  dsimp [d] at hdiff
  linarith only [(abs_le.mp ea).1,(abs_le.mp eb).2,hsum,hdiff]

end MertensCountedBand

end

section

namespace MertensWeightedSecant
open Real Finset

noncomputable abbrev cutHeight : ℝ := 2^100

def ZeroSet (Z : Finset ℂ) : Prop := ∀ z : ℂ, z ∈ Z ↔
  0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ cutHeight ∧ riemannZeta z = 0

theorem cutoff_remainder_from_hundred (x : ℝ) (hx : 0 < x) (hL : 100 ≤ log x) :
    2*(log cutHeight + 5)/cutHeight + 4/x ≤ (1e-26 : ℝ) := by
  have hlog2 : log (2 : ℝ) ≤ 0.694 := by linarith only [log_two_lt_d9]
  have hxlarge : (2 : ℝ)^100 ≤ x := by
    rw [← exp_log hx]
    calc (2:ℝ)^100 ≤ exp 1^100 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
         _ = exp 100 := by rw [← exp_nat_mul]; norm_num
         _ ≤ exp (log x) := exp_le_exp.mpr (by linarith)
  have h4 : 4/x ≤ 4/(2:ℝ)^100 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hxlarge
  unfold cutHeight
  rw [log_pow]; norm_num only [Nat.cast_ofNat]
  linarith only [hlog2,h4]

theorem cutoff_remainder (x : ℝ) (hx : 0 < x) (hL : 2999 ≤ log x) :
    2*(log cutHeight + 5)/cutHeight + 4/x ≤ (1e-26 : ℝ) :=
  cutoff_remainder_from_hundred x hx (by linarith only [hL])

theorem integrated_of_spectral_mass {x B : ℝ} (hx : 0<x) (hL : 100 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hmass : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1))
        ≤ B) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*(B+1e-26) := by
  classical
  have hx2 : 2 ≤ x := by linarith only [log_le_sub_one_of_pos hx,hL]
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x cutHeight hx2
    (by norm_num [cutHeight])
  let zeroTerm := fun y : ℝ => fun z : ℂ => (analyticOrderNatAt riemannZeta z:ℂ)*(y:ℂ)^(z+1)/(z*(z+1))
  let S := ∑ z ∈ Z, zeroTerm x z
  have hs : ‖S‖ ≤ x^2*(B) := by
    dsimp only [S]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmass Z hZ) (sq_nonneg x))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz0,hz1,_,hz3⟩ := (hZ z).mp hz
    have him := hγ z hz0 hz1 hz3
    have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
      rw [sq]; exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z+1)) him.le (norm_nonneg z)
    have hid : x^(z.re+1) = x^(z.re-1)*x^2 := by
      rw [sq,←mul_assoc,←Real.rpow_add_one hx.ne',sub_add_cancel,←Real.rpow_add_one hx.ne']
    dsimp only [zeroTerm]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.add_re,Complex.one_re,hid]
    apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden).trans_eq
    ring
  change ‖(MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S)‖ ≤ _ at he
  have hreal : |MertensHighPsi.integratedPsi x-x^2/2| ≤
      (2*x^2*(log cutHeight+5)/cutHeight+4*x) + x^2*(B) := by
    calc _ = ‖(MertensHighPsi.integratedPsi x:ℂ)-((x^2/2:ℝ):ℂ)‖ := by
           rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
         _ = ‖((MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S))-S‖ := by congr 1; abel
         _ ≤ _ := (norm_sub_le _ _).trans (add_le_add he hs)
  have hr := mul_le_mul_of_nonneg_right (cutoff_remainder_from_hundred x hx hL) (sq_nonneg x)
  have hi : (4/x)*x^2 = 4*x := by field_simp
  nlinarith only [hreal,hr,hi]


theorem integrated_from_shell_mass {x : ℝ} (hx : 0<x) (hL : 2999 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hmass : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1))
        ≤ (3000/log x)^4*1.754e-12) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*((3000/log x)^4*1.754e-12+1e-26) :=
  integrated_of_spectral_mass hx (by linarith only [hL]) hγ hmass

end MertensWeightedSecant

end

section

section
namespace MertensWeightedSecant

noncomputable abbrev ordinateMass (z : ℂ) : ℝ := (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2
noncomputable abbrev countBound (j : ℕ) : ℝ := 2*(0.694*j+5)/(2:ℝ)^j

/-- Partition an arbitrary finite set of zeros by dyadic height. The positive
multiplier f can incorporate a secant slope, a cutoff, or the constant one. -/
theorem finite_shell_majorant (Z : Finset ℂ) (x W : ℝ) (hW : 0 ≤ W)
    (k : ℕ → ℕ) (f : ℂ → ℝ) (g : ℕ → ℝ)
    (hlo : ∀ z ∈ Z, 4 < |z.im|) (hhi : ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^100)
    (hf : ∀ z ∈ Z, 0 ≤ f z) (hg : ∀ j ∈ Finset.Ico 2 100, 0 ≤ g j)
    (hdecay : ∀ j ∈ Finset.Ico 2 100, ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^(j+1) →
      x^(z.re-1) ≤ W/(2:ℝ)^(k j))
    (hweight : ∀ j ∈ Finset.Ico 2 100, ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^(j+1) → f z ≤ g j)
    (hmass : ∀ j ∈ Finset.Ico 2 100, ∀ F : Finset ℂ, F ⊆ Z →
        (∀ z ∈ F, (2:ℝ)^j < |z.im|) → ∑ z ∈ F, ordinateMass z ≤ countBound j) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      W*∑ j ∈ Finset.Ico 2 100, (countBound j / (2:ℝ)^(k j))*g j := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ (2:ℝ)^j)
  let F := fun z : ℂ => ordinateMass z*x^(z.re-1)*f z
  let S := fun j : ℕ => ∑ z ∈ P j,F z
  have hbase : S 2 = 0 := by
    have h : P 2 = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz => by
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact not_le_of_gt (hlo z hz))
    simp [S,h]
  have htop : P 100 = Z := Finset.filter_eq_self.mpr hhi
  have hstep (j : ℕ) (hj : j∈Finset.Ico 2 100) :
      S (j+1)-S j ≤ W*((countBound j / (2:ℝ)^(k j))*g j) := by
    let A := P j
    let B := P (j+1)
    have hsub : A ⊆ B := by
      intro z hz
      obtain ⟨hzZ,h⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,h.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    let E := B \ A
    have mem (z : ℂ) (hz : z∈E) : z∈Z ∧ (2:ℝ)^j < |z.im| ∧ |z.im| ≤ (2:ℝ)^(j+1) := by
      obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hZ,hh⟩ := Finset.mem_filter.mp hB
      exact ⟨hZ,lt_of_not_ge (fun h => hA (Finset.mem_filter.mpr ⟨hZ,h⟩)),hh⟩
    have hsum := Finset.sum_sdiff (f:=F) hsub
    have hcap := hmass j hj E (fun z hz => (mem z hz).1) (fun z hz => (mem z hz).2.1)
    let c := (W/(2:ℝ)^(k j))*g j
    have hc : 0 ≤ c := mul_nonneg (div_nonneg hW (by positivity)) (hg j hj)
    have each (z : ℂ) (hz : z ∈ E) : F z ≤ c*ordinateMass z := by
      obtain ⟨hZ,_,hhi'⟩ := mem z hz
      have hm : 0 ≤ ordinateMass z := by unfold ordinateMass; positivity
      have hdec := hdecay j hj z hZ hhi'
      have hwt := hweight j hj z hZ hhi'
      have hh := mul_le_mul hdec hwt (hf z hZ) (div_nonneg hW (by positivity))
      dsimp only [F,c]
      linarith only [mul_le_mul_of_nonneg_left hh hm]
    calc S (j+1)-S j = ∑ z∈E, F z := by change (∑ z∈B,F z)-(∑ z∈A,F z)=_; dsimp only [E]; linarith only [hsum]
         _ ≤ ∑ z∈E,c*ordinateMass z := Finset.sum_le_sum each
         _ ≤ c*countBound j := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcap hc
         _ = _ := by dsimp only [c]; ring
  have htel : ∑ j ∈ Finset.Ico 2 100, (S (j+1)-S j) = S 100-S 2 := by
    rw [Finset.sum_Ico_eq_sub _ (by decide),Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have h := Finset.sum_le_sum hstep
  rw [htel,hbase,sub_zero,←Finset.mul_sum] at h
  simpa only [S,F,htop] using h

end MertensWeightedSecant

end
end

section

namespace MertensCountedBand

open Complex Finset Real SchoenfeldRH MertensWeightedSecant

private def flip (z : ℂ) := 1-z
private theorem flip_flip (z : ℂ) : flip (flip z) = z := by unfold flip; ring
private theorem flip_inj : Function.Injective flip := fun x y h => by
  simpa only [flip_flip] using congrArg flip h
private theorem flip_re (z : ℂ) : (flip z).re = 1-z.re := by simp [flip]
private theorem flip_im (z : ℂ) : (flip z).im = -z.im := by simp [flip]

private theorem flipped_strip {z : ℂ} (h : 0 < z.re ∧ z.re < 1) :
    0 < (flip z).re ∧ (flip z).re < 1 := by rw [flip_re]; constructor <;> linarith [h.1,h.2]

private theorem flip_zero {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) (hz : riemannZeta z = 0) :
    riemannZeta (flip z) = 0 := by
  have eqv (w : ℂ) (h : 0 < w.re ∧ w.re < 1) := XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) w h
  apply (eqv _ (flipped_strip hs)).mpr
  simpa only [flip, riemannXi_one_sub] using (eqv z hs).mp hz

/-- The functional equation and the simple affine change of variables preserve multiplicity. -/
private theorem flip_order {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) :
    analyticOrderNatAt riemannZeta (flip z) = analyticOrderNatAt riemannZeta z := by
  have ord (w : ℂ) (h : 0 < w.re ∧ w.re < 1) := XiZetaOrder.order_eq riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) differentiable_riemannXi w h
  rw [ord _ (flipped_strip hs), ord _ hs]
  have hd : HasDerivAt flip (-1 : ℂ) z := by
    exact (hasDerivAt_id z).const_sub (1:ℂ)
  have ha : AnalyticAt ℂ flip z := by unfold flip; fun_prop
  have hc := analyticOrderAt_comp_of_deriv_ne_zero (f:=riemannXi) ha (by rw [hd.deriv]; norm_num)
  have he : riemannXi ∘ flip = riemannXi := funext riemannXi_one_sub
  rw [he] at hc
  exact congrArg ENat.toNat hc.symm

private theorem flip_mass {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) :
    ordinateMass (flip z) = ordinateMass z := by
  simp only [ordinateMass, flip_order hs, flip_im, abs_neg]

/-- Converting negative ordinates to positive ones using `1-z` suffices for a band in `|Im z|`. -/
theorem two_sign_count {g G : ℝ} (hg : 3 ≤ g) (hGG : g ≤ G) (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ g < |z.im| ∧ |z.im| ≤ G ∧ riemannZeta z = 0) :
    (∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      2*((G-g)/(2*π)*Real.log (G/(2*π)) + 0.2*(Real.log g+Real.log G) + 10) := by
  classical
  let P := F.filter (fun z => 0 < z.im)
  let N := F.filter (fun z => ¬ 0 < z.im)
  have hp := positive_band_count hg hGG P (fun z hz => by
    obtain ⟨hF,hpos⟩ := Finset.mem_filter.mp hz
    simpa only [abs_of_pos hpos] using hf z hF)
  have hn := positive_band_count hg hGG (N.image flip) (fun w hw => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hF,hneg⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,hg',hG',hz'⟩ := hf z hF
    obtain ⟨h0',h1'⟩ := flipped_strip ⟨h0,h1⟩
    rw [abs_of_nonpos (le_of_not_gt hneg)] at hg' hG'
    exact ⟨h0',h1',by simpa only [flip_im] using hg',by simpa only [flip_im] using hG',flip_zero ⟨h0,h1⟩ hz'⟩)
  rw [Finset.sum_image (g:=flip) (fun _ _ _ _ h => flip_inj h)] at hn
  have hsame : (∑ z ∈ N, (analyticOrderNatAt riemannZeta (flip z):ℝ)) =
      ∑ z ∈ N, (analyticOrderNatAt riemannZeta z:ℝ) := by
    apply sum_congr rfl
    intro z hz
    have h := hf z (Finset.mem_filter.mp hz).1
    rw [flip_order ⟨h.1,h.2.1⟩]
  rw [hsame] at hn
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun z => 0 < z.im)
    (fun z => (analyticOrderNatAt riemannZeta z : ℝ))
  change (∑ z ∈ P, _) + (∑ z ∈ N, _) = _ at hsplit
  linarith only [hp,hn,hsplit]

theorem ordinate_mass_le {g G : ℝ} (hg : 3 ≤ g) (hGG : g ≤ G) (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ g < |z.im| ∧ |z.im| ≤ G ∧ riemannZeta z = 0) :
    (∑ z ∈ F, ordinateMass z) ≤
      (2*((G-g)/(2*π)*Real.log (G/(2*π)) + 0.2*(Real.log g+Real.log G) + 10))/g^2 := by
  calc _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannZeta z:ℝ)/g^2 := by
          apply sum_le_sum
          intro z hz
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
            (pow_le_pow_left₀ (by linarith) (hf z hz).2.2.1.le 2)
       _ ≤ _ := by rw [←sum_div]; exact div_le_div_of_nonneg_right (two_sign_count hg hGG F hf) (sq_nonneg _)

noncomputable def band (Z : Finset ℂ) (g G : ℝ) : Finset ℂ := by
  classical
  exact Z.filter (fun z => g < |z.im| ∧ |z.im| ≤ G)

/-- The average weight on a full band contains at most one large-real-part contribution per pair. -/
theorem paired_band_bound (Z : Finset ℂ) (hZ : ZeroSet Z) (g G x A R : ℝ)
    (hA : ∀ z ∈ band Z g G, x^(z.re-1) ≤ A)
    (hR : ∀ z ∈ band Z g G, z.re ≤ 1/2 → x^(z.re-1) ≤ R) :
    (∑ z ∈ band Z g G, ordinateMass z*x^(z.re-1)) ≤
      ((A+R)/2)*(∑ z ∈ band Z g G, ordinateMass z) := by
  classical
  let F := band Z g G
  let w := fun z : ℂ => ordinateMass z*x^(z.re-1)
  have crit (z : ℂ) (hz : z ∈ F) := (hZ z).mp (Finset.mem_filter.mp hz).1
  have hflip (z : ℂ) (hz : z ∈ F) : flip z ∈ F := by
    obtain ⟨h₀,h₁,hT,hζ⟩ := crit z hz
    have hs := flipped_strip ⟨h₀,h₁⟩
    have hh : |(flip z).im| = |z.im| := by rw [flip_im,abs_neg]
    refine Finset.mem_filter.mpr ⟨(hZ _).mpr ⟨hs.1,hs.2,by simpa only [hh] using hT,flip_zero ⟨h₀,h₁⟩ hζ⟩, ?_⟩
    simpa only [hh] using (Finset.mem_filter.mp hz).2
  have hperm : (∑ z ∈ F, w (flip z)) = ∑ z ∈ F, w z := by
    exact Finset.sum_bij' (fun z _ => flip z) (fun z _ => flip z) hflip hflip
      (fun z _ => flip_flip z) (fun z _ => flip_flip z) (fun _ _ => rfl)
  have hpair (z : ℂ) (hz : z ∈ F) : w z + w (flip z) ≤ (A+R)*ordinateMass z := by
    have h := crit z hz
    have hf := hflip z hz
    have he : x^(z.re-1)+x^((flip z).re-1) ≤ A+R := by
      by_cases hb : z.re ≤ 1/2
      · linarith only [hR z hz hb,hA _ hf]
      · have hlow : (flip z).re ≤ 1/2 := by rw [flip_re]; linarith
        linarith only [hA z hz,hR _ hf hlow]
    dsimp only [w]
    rw [flip_mass ⟨h.1,h.2.1⟩,←mul_add,mul_comm (A+R)]
    exact mul_le_mul_of_nonneg_left he (by unfold ordinateMass; positivity)
  have hs := sum_le_sum hpair
  rw [sum_add_distrib,hperm,←mul_sum] at hs
  change (∑ z ∈ F,w z) ≤ ((A+R)/2)*(∑ z ∈ F,ordinateMass z)
  linarith only [hs]

end MertensCountedBand

end

section

namespace MertensWeightedSecant

def shellK (j : ℕ) : ℕ := 299900000 / (694 * (694*j+944))

def shellWeightRat (j : ℕ) : ℚ :=
  (694*(j:ℚ)+5000)/(500*(2:ℚ)^(j+shellK j))

noncomputable def shellWeight (j : ℕ) : ℝ :=
  (694*(j:ℝ)+5000)/(500*(2:ℝ)^(j+shellK j))

private theorem weight_cast (j : ℕ) : ((shellWeightRat j : ℚ) : ℝ) = shellWeight j := by
  simp [shellWeightRat, shellWeight]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem shellMassRat :
    (∑ j ∈ Finset.Ico 2 100, shellWeightRat j) ≤ (1754 / 10^15 : ℚ) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem shellSlopeRat :
    (∑ j ∈ Finset.Ico 2 100, shellWeightRat j * min ((2:ℚ)^(j+1)) 1000000) ≤
      (1700 / 10^9 : ℚ) := by
  decide +kernel

/-- Normalized absolute mass of the dyadic zero shells at log x = 3000. -/
theorem shellMassSum :
    (∑ j ∈ Finset.Ico 2 100, shellWeight j) ≤ (1.754e-12 : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr shellMassRat
  push_cast [weight_cast] at h
  convert h using 1 <;> norm_num

/-- Normalized contribution to a secant of relative width 2e-6. -/
theorem shellSlopeSum :
    (∑ j ∈ Finset.Ico 2 100, shellWeight j * min ((2:ℝ)^(j+1)) 1000000) ≤
      (1.700e-6 : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr shellSlopeRat
  push_cast [weight_cast] at h
  convert h using 1 <;> norm_num

theorem shellWeight_eq (j : ℕ) :
    shellWeight j = (2*(0.694*(j:ℝ)+5)/(2:ℝ)^j)/(2:ℝ)^(shellK j) := by
  unfold shellWeight
  rw [pow_add]
  field_simp
  <;> ring

end MertensWeightedSecant

end

section

namespace MertensWeightedSecant

open Real

noncomputable def shellDen (j : ℕ) : ℝ := 10*(0.694*((j:ℝ)+1)+1/4)

/-- The logarithmic zero-free denominator admits this rational dyadic bound. -/
theorem log_shell {y : ℝ} {j : ℕ} (hj : 2 ≤ j) (hy : |y| ≤ (2 : ℝ)^(j+1)) :
    10 * log (|y|+2) ≤ shellDen j := by
  let G := (2 : ℝ)^(j+1)
  have hG : (8 : ℝ) ≤ G := by
    calc (8 : ℝ) = 2^3 := by norm_num
         _ ≤ G := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGp : 0 < G := by linarith
  have heq : G+2 = G*(1+2/G) := by field_simp
  have hs := log_le_sub_one_of_pos (show 0 < 1+2/G by positivity)
  have hq : 2/G ≤ (1/4 : ℝ) := (div_le_iff₀ hGp).2 (by linarith)
  have hlog : log G ≤ 0.694*((j:ℝ)+1) := by
    dsimp [G]; rw [log_pow]; push_cast
    have hjp : (0 : ℝ) ≤ (j:ℝ)+1 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left
      (by linarith only [log_two_lt_d9] : log (2:ℝ) ≤ 0.694) hjp]
  have hw := log_le_log (show 0 < |y|+2 by positivity) (show |y|+2 ≤ G+2 by dsimp [G]; linarith)
  change log (|y|+2) ≤ log (G+2) at hw
  rw [heq, log_mul hGp.ne' (by positivity : (1+2/G)≠0)] at hw
  unfold shellDen
  linarith only [hlog,hs,hq,hw]

theorem shellK_bound (j : ℕ) : (shellK j:ℝ)*0.694*shellDen j ≤ 2999 := by
  have h : shellK j * (694*(694*j+944)) ≤ 299900000 :=
    Nat.div_mul_le_self _ _
  have h' : (shellK j:ℝ)*(694*(694*(j:ℝ)+944)) ≤ 299900000 := by exact_mod_cast h
  unfold shellDen
  linarith only [h']

/-- On each finite dyadic shell the verified strip gives a fourth-power
decay in log x, while retaining the exact dyadic coefficient at 3000. -/
theorem zero_band_power {x : ℝ} (hx : 0<x) (hL : 2999≤Real.log x)
    {j : ℕ} (hj : j∈Finset.Ico 2 100) {z : ℂ} (hγ : |z.im| ≤ (2:ℝ)^(j+1))
    (hstrip : z.re ≤ 1 - 1/(10*Real.log (|z.im|+2))) :
    x^(z.re-1) ≤ (3000/Real.log x)^4/(2:ℝ)^(shellK j) := by
  let L := log x
  let D := shellDen j
  let u := L/2999
  have hL' : 2999 ≤ L := hL
  have hD : 0 < D := by unfold D shellDen; positivity
  have hu1 : 1 ≤ u := (one_le_div (by norm_num)).2 hL'
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hl0 : 0 < L := by linarith only [hL']
  obtain ⟨hj2,hj100⟩ := Finset.mem_Ico.mp hj
  have hj' : (j:ℝ) < 100 := by exact_mod_cast hj100
  have hfour : 4*D ≤ 2999 := by dsimp [D,shellDen]; linarith
  have h0 : 0 < 10*log (|z.im|+2) :=
    mul_pos (by norm_num) (log_pos (by linarith [abs_nonneg z.im]))
  have hr := one_div_le_one_div_of_le h0 (log_shell hj2 hγ)
  have hz := mul_le_mul_of_nonneg_right (hstrip.trans (sub_le_sub_left hr 1)) hl0.le
  have hh := mul_le_mul_of_nonneg_right hfour (sub_nonneg.mpr hu1)
  have hh' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) (show 0 ≤ 4*D by positivity)
  have heq : 2999*(u-1)=L-2999 := by dsimp [u]; ring
  have hkp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith only [log_two_lt_d9])
      (Nat.cast_nonneg (shellK j) (α:=ℝ))) hD.le
  have hkk : (shellK j:ℝ)*0.694*D ≤ 2999 := shellK_bound j
  have hlog : 4*log u + (shellK j:ℝ)*log 2 ≤ L / D := by
    apply (le_div_iff₀ hD).2
    linarith only [hh,hh',heq,hkp,hkk]
  have hE : log x*(z.re-1) ≤ -(4*log u + (shellK j:ℝ)*log 2) := by
    rw [div_eq_mul_one_div] at hlog
    change (z.re*L ≤ (1-1/D)*L) at hz
    change L*(z.re-1) ≤ _
    linarith only [hlog,hz]
  rw [Real.rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hE).trans
  rw [exp_neg, exp_add, show (4:ℝ)*log u=(4:ℕ)*log u by norm_num, exp_nat_mul,
    exp_log hu, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2), mul_inv_rev, ← inv_pow u 4]
  have hi : u⁻¹ = 2999/L := by dsimp [u]; rw [inv_div]
  rw [hi]
  change ((2:ℝ)^(shellK j))⁻¹*(2999/L)^4 ≤ (3000/L)^4/(2:ℝ)^(shellK j)
  calc
    _ ≤ ((2:ℝ)^(shellK j))⁻¹ * (3000/L)^4 := by gcongr <;> norm_num
    _ = _ := by ring

end MertensWeightedSecant


end

section

namespace MertensDyadic
open Complex SchoenfeldRH

theorem tail_mass (t : ℝ) (ht : 3 ≤ t) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧ t < |z.im|) :
    ∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2 ≤ 2*(Real.log t+5)/t := by
  classical
  let X := F.subtype (fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
  have hh (j : UnconditionalZeroTail.CriticalZero) (hj : j ∈ X) : t < |j.val.im| :=
    (hF j.val (Finset.mem_subtype.mp hj)).2.2.2
  have h := UnconditionalZeroTail.transported_tail riemannXi differentiable_riemannXi
    (fun s h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    riemannXi_zero_re_mem xiConst two_mul_xiConst_lt t ht
    (fun _ h => hasSum_hadamard_riemannXi h) (re_logDeriv_riemannXi_le (by linarith)) X hh
  have hs : (∑ z ∈ X, (analyticOrderNatAt riemannZeta z.val : ℝ)/|z.val.im|^2) =
      ∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2 := by
    unfold X
    apply Finset.sum_subtype_of_mem (fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)
    intro z hz
    exact ⟨(hF z hz).1,(hF z hz).2.1,(hF z hz).2.2.1⟩
  rwa [hs] at h

end MertensDyadic

end

section

namespace MertensWeightedSecant
open Real

theorem spectral_shell_counts (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
    (j : ℕ) (hj : j ∈ Finset.Ico 2 100) (F : Finset ℂ) (hsub : F ⊆ Z)
    (hh : ∀ z ∈ F, (2:ℝ)^j < |z.im|) : ∑ z ∈ F, ordinateMass z ≤ countBound j := by
  have ht : (3:ℝ) ≤ 2^j := (by norm_num : (3:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).1)
  have h := MertensDyadic.tail_mass _ ht F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := hZ z (hsub hz)
    exact ⟨ha,hb,hζ,hh z hz⟩)
  rw [Real.log_pow] at h
  apply h.trans
  unfold countBound
  rw [mul_comm (0.694:ℝ) (j:ℝ)]
  gcongr
  linarith [Real.log_two_lt_d9]

theorem zero_height_four (z : ℂ) (h : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    4 < |z.im| := by
  have hξ := (XiZetaOrder.zero_iff Complex.riemannXi
    (fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1) z ⟨h.1,h.2.1⟩).mp h.2.2
  have h39 := MertensLowZero.xi_im_sq_gt_39 hξ
  by_contra! hh
  have u := pow_le_pow_left₀ (abs_nonneg z.im) hh 2
  rw [sq_abs] at u
  linarith

theorem weighted_spectrum {x : ℝ} (hx : 0 < x) (hL : 2999 ≤ log x)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
    (hT : ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^100)
    (hstrip : ∀ z ∈ Z, z.re ≤ 1-1/(10*log (|z.im|+2))) :
    (∑ z ∈ Z, ordinateMass z * x^(z.re-1)) ≤ (3000/log x)^4*1.754e-12 ∧
    (∑ z ∈ Z, ordinateMass z * x^(z.re-1) * min |z.im| 1000000) ≤
      (3000/log x)^4*1.700e-6 := by
  have hdec (j : ℕ) (hj : j∈Finset.Ico 2 100) (z : ℂ) (hz : z∈Z) (hi : |z.im| ≤ (2:ℝ)^(j+1)) :=
    zero_band_power hx hL hj hi (hstrip z hz)
  have heq (j : ℕ) : countBound j / (2:ℝ)^(shellK j) = shellWeight j :=
    (shellWeight_eq j).symm
  have h0 := fun z hz => zero_height_four z (hZ z hz)
  constructor
  · have h := finite_shell_majorant Z x ((3000/log x)^4) (by positivity) shellK
      (fun _ => 1) (fun _ => 1) h0 hT (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      hdec (fun _ _ _ _ _ => le_rfl) (spectral_shell_counts Z hZ)
    simp only [heq,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left shellMassSum (by positivity))
  · have h := finite_shell_majorant Z x ((3000/log x)^4) (by positivity) shellK
      (fun z => min |z.im| 1000000) (fun j => min ((2:ℝ)^(j+1)) 1000000) h0 hT
      (fun _ _ => le_min (abs_nonneg _) (by norm_num))
      (fun _ _ => le_min (by positivity) (by norm_num))
      hdec (fun _ _ _ _ hi => min_le_min_right _ hi) (spectral_shell_counts Z hZ)
    simp only [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left shellSlopeSum (by positivity))

end MertensWeightedSecant

end

section

namespace MertensOffsetBand

open Real Finset MertensCountedBand MertensWeightedSecant

/-- The same certified exponential approximation works for any positive
rational strip denominator and any nonnegative logarithmic cutoff. -/
theorem power_decay {x b : ℝ} (hx : 0 < x) (K : ℕ) (hL : (K:ℝ) ≤ log x)
    (d : ℚ) (hd : 0 < d) (hb : b ≤ 1-1/(d:ℝ)) :
    x^(b-1) ≤ (decayQ K d : ℝ) := by
  let c : ℝ := 0.693148
  let k := bits K d
  let s := (K:ℝ)/(d:ℝ)-c*(k:ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : (k:ℚ) ≤ (K:ℚ)/(693148/1000000*d) := Nat.floor_le (by positivity)
  have hr := (Rat.cast_le (K:=ℝ)).mpr hn
  push_cast at hr
  have hden : (0:ℝ) < 693148/1000000*(d:ℝ) := by positivity
  have hh := (le_div_iff₀ hden).mp hr
  have hs : 0 ≤ s := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').2
    dsimp [c]
    linarith only [hh]
  have hlog : 0 ≤ log x := (Nat.cast_nonneg K).trans hL
  have hz := mul_le_mul_of_nonneg_right hb hlog
  have hdiv := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hd'.le)
  have hmain : log x*(b-1) ≤ -((K:ℝ)/(d:ℝ)) := by
    rw [one_div] at hz
    rw [div_eq_mul_inv]
    linarith only [hz,hdiv]
  have h2 : (2:ℝ)^k ≤ exp (c*(k:ℝ)) := by
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    apply (log_le_iff_le_exp (by norm_num : 0 < (2:ℝ))).mp
    dsimp [c]; linarith only [log_two_lt_d9]
  have hp : 0 < 1+s/4 := by linarith
  have h4 := pow_le_pow_left₀ hp.le (by linarith only [add_one_le_exp (s/4)] : 1+s/4 ≤ exp (s/4)) 4
  rw [show exp (s/4)^4 = exp s by rw [←exp_nat_mul]; congr 1; push_cast; ring] at h4
  have he := mul_le_mul h2 h4 (pow_nonneg hp.le _) (exp_pos _).le
  rw [←exp_add,show c*(k:ℝ)+s = (K:ℝ)/(d:ℝ) by dsimp [s]; ring] at he
  rw [rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hmain).trans
  rw [exp_neg,←one_div]
  have hbound := one_div_le_one_div_of_le (mul_pos (by positivity : 0 < (2:ℝ)^k) (pow_pos hp _)) he
  apply hbound.trans_eq
  simp only [decayQ,residual,k,s,c]
  push_cast
  norm_num

private theorem on_bound {x b : ℝ} (hx : 0 < x) (hL : 1944 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0≤log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 1000*log 2=(1000:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem off_bound {x : ℝ} (hx : 0<x) (hL : 1944 ≤ log x) (n : ℕ)
    (z : ℂ) (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z=0)
    (hi : |z.im| ≤ upper n) : x^(z.re-1) ≤ off 1944 n := by
  have h₀ := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hi).trans (log_upper_le n)
  have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ bandDen n := by
    rw [bandDen_eq]; gcongr
  have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
  apply power_decay hx 1944 hL (bandDenQ n) hd
  exact (MertensStechkin.zeta_region_offset ha hb hz).trans
    (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

/-- Aggregate a nonnegative spectral multiplier against the same ordinate
mass estimates and critical-line symmetry on the 784 counted bands. -/
private theorem sum_majorant {x : ℝ} (hx : 0 < x) (hL : 1944 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) (f : ℂ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Ico 16 800, 0 ≤ B n)
    (hle : ∀ n ∈ Finset.Ico 16 800, ∀ z ∈ band Z (grid n) (upper n), f z ≤ B n) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      ∑ n ∈ Finset.Ico 16 800, weight 1944 n*B n := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid _ _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
  have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc' : ∑ z∈F, ordinateMass z ≤ countCap n := by
    rw [countCap_eq]
    exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
  have hp := paired_band_bound Z hZ (grid n) (upper n) x (off 1944 n) onWeight
    (fun z hz => off_bound hx hL n z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hcoef : 0 ≤ (off 1944 n+onWeight)/2 := by
    dsimp [off,decayQ,onWeight,onWeightQ]
    positivity
  have hmass : ∑ z∈F, ordinateMass z*x^(z.re-1) ≤ weight 1944 n := by
    rw [weight_eq]
    apply hp.trans
    have hm := mul_le_mul_of_nonneg_left hc' hcoef
    linarith only [hm]
  calc
    _ ≤ ∑ z∈F, (ordinateMass z*x^(z.re-1))*B n := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hle n hn z hz) (by unfold ordinateMass; positivity)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (hB n hn)

theorem counted_spectrum {x : ℝ} (hx : 0<x) (hL : 1944 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z∈Z, ordinateMass z*x^(z.re-1)) ≤ 2.4e-12 ∧
    (∑ z∈Z, ordinateMass z*x^(z.re-1)*min |z.im| (2/2.7e-6)) ≤ 1.549e-6 := by
  constructor
  · have h := sum_majorant hx hL Z hZ (fun _ => 1) (fun _ => 1)
      (fun _ _ => by norm_num) (fun _ _ _ _ => le_rfl)
    simp only [mul_one] at h
    exact h.trans mass_sum
  · exact (sum_majorant hx hL Z hZ (fun z => min |z.im| (2/2.7e-6))
      (fun n => min (upper n) (2/2.7e-6))
      (fun n hn => le_min (by linarith only [grid_ge_four hn,grid_le_upper n]) (by norm_num))
      (fun _ _ _ hz => min_le_min_right _ (Finset.mem_filter.mp hz).2.2)).trans slope_sum

end MertensOffsetBand

end

section

namespace MertensE064
open Real Finset MertensCountedBand MertensWeightedSecant

private theorem on_bound {x b : ℝ} (hx : 0<x) (hL : 1499 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ MertensCountedBand.onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 1000*log 2=(1000:ℕ)*log 2 by norm_num, exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem off_bound (strip : NewRegion) {x : ℝ} (hx : 0<x) (hL : 1499 ≤ log x)
    (n : ℕ) (z : ℂ) (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z=0)
    (hlo : grid n < |z.im|) (hi : |z.im| ≤ upper n) : x^(z.re-1) ≤ offWeight n := by
  have ht := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hi).trans (log_upper_le n)
  by_cases hswitch : 22500 ≤ gridQ n
  · have hg : 22500 ≤ grid n := by change 22500 ≤ (gridQ n : ℝ); exact_mod_cast hswitch
    have ht' := hg.trans hlo.le
    have hlog0 := log_le_log (by norm_num : (0:ℝ)<22500) ht'
    have h4 : 4 ≤ log (22500:ℝ) := by
      apply (le_log_iff_exp_le (by norm_num)).2
      calc exp 4 = exp 1^4 := by norm_num
           _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
           _ ≤ _ := by norm_num
    have hp : 0 < 9.76*(log |z.im|-2.65) := by linarith only [h4,hlog0]
    have hd : 9.76*(log |z.im|-2.65) ≤ (denQ n:ℝ) := by
      simp only [denQ,if_pos hswitch]
      push_cast
      apply le_trans _ (le_max_right _ _)
      change 9.76*(log |z.im|-2.65) ≤ (976/100)*(logCap n-265/100)
      linarith only [hlog]
    have hdq : 0<denQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hd)
    apply MertensOffsetBand.power_decay hx 1499 hL (denQ n) hdq
    exact (strip z ha hb hz ht').trans (sub_le_sub_left (one_div_le_one_div_of_le hp hd) 1)
  · have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ (denQ n:ℝ) := by
      simp only [denQ, if_neg hswitch]
      change _ ≤ MertensOffsetBand.bandDen n
      rw [MertensOffsetBand.bandDen_eq]; gcongr
    have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hdq : 0<denQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
    apply MertensOffsetBand.power_decay hx 1499 hL (denQ n) hdq
    exact (MertensStechkin.zeta_region_offset ha hb hz).trans
      (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

/-- Aggregate a nonnegative spectral multiplier against the same ordinate
mass estimates and critical-line symmetry on the 784 counted bands. -/
private theorem sum_majorant (strip : NewRegion) {x : ℝ} (hx : 0 < x) (hL : 1499 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) (f : ℂ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Ico 16 800, 0 ≤ B n)
    (hle : ∀ n ∈ Finset.Ico 16 800, ∀ z ∈ band Z (grid n) (upper n), f z ≤ B n) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      ∑ n ∈ Finset.Ico 16 800, weight n*B n := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid _ _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
  have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc' : ∑ z∈F, ordinateMass z ≤ countCap n := by
    rw [countCap_eq]
    exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
  have hp := paired_band_bound Z hZ (grid n) (upper n) x (offWeight n) onWeight
    (fun z hz => off_bound strip hx hL n z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.1 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hcoef : 0 ≤ (offWeight n+onWeight)/2 := by
    dsimp [MertensE064.offWeight,MertensOffsetBand.decayQ,onWeight,onWeightQ]
    positivity
  have hmass : ∑ z∈F, ordinateMass z*x^(z.re-1) ≤ weight n := by
    rw [weight_eq]
    apply hp.trans
    have hm := mul_le_mul_of_nonneg_left hc' hcoef
    linarith only [hm]
  calc
    _ ≤ ∑ z∈F, (ordinateMass z*x^(z.re-1))*B n := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hle n hn z hz) (by unfold ordinateMass; positivity)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (hB n hn)

private theorem low_spectrum (strip : NewRegion) {x : ℝ} (hx : 0 < x) (hL : 1499 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*profile |z.im|) ≤ 1.217e-6 := by
  apply (sum_majorant strip hx hL Z hZ _ multiplier (fun n hn => ?_) (fun n hn z hz => ?_)).trans weight_sum
  · exact (profile_nonneg (t:=grid n) (by linarith only [grid_ge_four hn])).trans
      (profile_le hn le_rfl (grid_le_upper n))
  · exact profile_le hn (Finset.mem_filter.mp hz).2.1.le (Finset.mem_filter.mp hz).2.2

set_option maxRecDepth 6000 in
private theorem high_profile {t : ℝ} (ht : cutHeight ≤ t) : profile t ≤ 0.001 := by
  have hT : 0 < cutHeight := by norm_num [cutHeight]
  have hp := hT.trans_le ht
  have h1 : (1:ℝ) ≤ t := (by norm_num [cutHeight] : (1:ℝ) ≤ cutHeight).trans ht
  have hfac : boxFactor t ≤ 1.000001^2/(halfWidth*t)^2 := by
    unfold boxFactor
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hmain : (t+1)*boxFactor t ≤ (2*1.000001^2/halfWidth^2)/cutHeight := by
    calc _ ≤ (2*t)*(1.000001^2/(halfWidth*t)^2) :=
           mul_le_mul (by linarith only [h1]) hfac (boxFactor_nonneg _) (by positivity)
         _ = (2*1.000001^2/halfWidth^2)/t := by field_simp [hp.ne',halfWidth]
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT ht
  have hlast := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4.1) hT ht
  unfold profile
  apply (add_le_add (add_le_add hmain (le_rfl : (1:ℝ)/1499 ≤ 1/1499)) hlast).trans
  norm_num [halfWidth,cutHeight]

set_option maxRecDepth 6000 in
/-- Full finite-set estimate; the input need not be closed under the zeta symmetries. -/
theorem finite_spectrum (strip : NewRegion) {u : ℝ} (hu : 1499 ≤ u) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    (∑ z ∈ F, ordinateMass z * exp (u*(z.re-1)) * profile |z.im|) ≤ 1.218e-6 := by
  classical
  have hT : 3 ≤ cutHeight := by norm_num [cutHeight]
  obtain ⟨Z,hZ,_⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 cutHeight (by norm_num) hT
  let f := fun z : ℂ => ordinateMass z * exp (u*(z.re-1)) * profile |z.im|
  let G := F.filter (fun z => |z.im| ≤ cutHeight)
  let H := F.filter (fun z => ¬ |z.im| ≤ cutHeight)
  have incl : G ⊆ Z := by
    intro z hz
    obtain ⟨hmem,hgt⟩ := mem_filter.mp hz
    have ⟨ha,hb,hζ⟩ := hF z hmem
    exact (hZ z).mpr ⟨ha,hb,hgt,hζ⟩
  have low : (∑ z ∈ G, f z) ≤ 1.217e-6 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg incl (fun z _ _ =>
      mul_nonneg (mul_nonneg (by unfold ordinateMass; positivity) (exp_pos _).le) (profile_nonneg (abs_nonneg z.im)))).trans
    have h  := low_spectrum strip (exp_pos u) (by simpa using hu) Z hZ
    simpa only [f,Real.rpow_def_of_pos (exp_pos u),Real.log_exp] using h
  have high_mem {z : ℂ} (hz : z ∈ H) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 ∧ cutHeight < |z.im| := by
    obtain ⟨hmem,hnot⟩ := mem_filter.mp hz
    have h := hF z hmem
    exact ⟨h.1,h.2.1,h.2.2,lt_of_not_ge hnot⟩
  have mass := MertensDyadic.tail_mass cutHeight hT H (fun _ hz => high_mem hz)
  have logT : log cutHeight ≤ 70 := by
    rw [show cutHeight = (2:ℝ)^100 by rfl, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have cap : 2*(log cutHeight+5)/cutHeight ≤ 1e-6 :=
    (div_le_div_of_nonneg_right (by linarith only [logT] : 2*(log cutHeight+5) ≤ 150)
      (by norm_num [cutHeight])).trans (by norm_num [cutHeight])
  have tiny : (∑ z ∈ H, f z) ≤ 1e-9 := by
    calc _ ≤ ∑ z ∈ H, ordinateMass z*0.001 := Finset.sum_le_sum (fun z hz => by
                have h := high_mem hz
                have he : exp (u*(z.re-1)) ≤ 1 := exp_le_one_iff.mpr
                  (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu]) (by linarith only [h.2.1]))
                dsimp only [f]
                apply mul_le_mul (mul_le_of_le_one_right (by unfold ordinateMass; positivity) he)
                  (high_profile h.2.2.2.le) (profile_nonneg (abs_nonneg _)) (by unfold ordinateMass; positivity))
         _ = (∑ z ∈ H, ordinateMass z)*0.001 := by rw [Finset.sum_mul]
         _ ≤ (1e-6:ℝ)*0.001 := mul_le_mul_of_nonneg_right (mass.trans cap) (by norm_num)
         _ = _ := by norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun z => |z.im| ≤ cutHeight) f
  change (∑ z ∈ G, f z) + (∑ z ∈ H, f z) = ∑ z ∈ F, f z at hsplit
  change (∑ z ∈ F, f z) ≤ _
  linarith only [hsplit,low,tiny]

/-- Entry point for a finite sum of zero terms bounded individually by the profile. -/
theorem finite_majorant (strip : NewRegion) {u : ℝ} (hu : 1499 ≤ u) (F : Finset UnconditionalZeroTail.CriticalZero)
    (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h : ∀ z ∈ F, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile |z.val.im|) :
    (∑ z ∈ F, f z) ≤ 1.218e-6 := by
  classical
  let Z := F.image (fun z : UnconditionalZeroTail.CriticalZero => z.val)
  have crit (z : ℂ) (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact w.property
  have hs := finite_spectrum strip hu Z crit
  dsimp only [Z] at hs
  rw [Finset.sum_image (g:=fun z : UnconditionalZeroTail.CriticalZero => z.val)
    (fun _ _ _ _ he => Subtype.ext he)] at hs
  exact (Finset.sum_le_sum h).trans hs

/-- Summability and the same cap for any nonnegative dominating-error summands. -/
theorem series_majorant (strip : NewRegion) {u : ℝ} (hu : 1499 ≤ u) (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ z, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile |z.val.im|) :
    Summable f ∧ ∑' z, f z ≤ 1.218e-6 := by
  have hF (F : Finset UnconditionalZeroTail.CriticalZero) := finite_majorant strip hu F f (fun z _ => h z)
  exact ⟨summable_of_sum_le h0 hF, Real.tsum_le_of_sum_le h0 hF⟩

end MertensE064




end

section

namespace MertensStechkin

open Complex

/-- The primitive integer coefficients of the degree-seven trigonometric weight. -/
def weightedSeven (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  7701558 * f 0 + 12654322 * f t + 6737768 * f (2*t) + 1884501 * f (3*t) +
    9234 * f (4*t) + 3961 * f (5*t) + 191568 * f (6*t) + 97344 * f (7*t)

private theorem seven_cos_step (u t : ℝ) :
    Real.cos (u+t) = 2 * Real.cos u * Real.cos t - Real.cos (u-t) := by
  rw [Real.cos_add, Real.cos_sub]; ring

theorem seven_polynomial_identity (t : ℝ) :
    weightedSeven Real.cos t =
      16 * (1+Real.cos t) * (16*Real.cos t+13)^2 * (3*Real.cos t+1)^2 *
        ((13*Real.cos t-15)^2+64) := by
  have h4 : Real.cos (4*t) = 2*Real.cos (3*t)*Real.cos t-Real.cos (2*t) := by
    simpa only [show 3*t+t=4*t by ring, show 3*t-t=2*t by ring] using seven_cos_step (3*t) t
  have h5 : Real.cos (5*t) = 2*Real.cos (4*t)*Real.cos t-Real.cos (3*t) := by
    simpa only [show 4*t+t=5*t by ring, show 4*t-t=3*t by ring] using seven_cos_step (4*t) t
  have h6 : Real.cos (6*t) = 2*Real.cos (5*t)*Real.cos t-Real.cos (4*t) := by
    simpa only [show 5*t+t=6*t by ring, show 5*t-t=4*t by ring] using seven_cos_step (5*t) t
  have h7 : Real.cos (7*t) = 2*Real.cos (6*t)*Real.cos t-Real.cos (5*t) := by
    simpa only [show 6*t+t=7*t by ring, show 6*t-t=5*t by ring] using seven_cos_step (6*t) t
  unfold weightedSeven
  simp only [h7,h6,h5,h4,Real.cos_three_mul,Real.cos_two_mul,Real.cos_zero]
  ring

theorem seven_cos_nonneg (t : ℝ) : 0 ≤ weightedSeven Real.cos t := by
  rw [seven_polynomial_identity]
  have h : 0 ≤ 1+Real.cos t := by linarith only [Real.neg_one_le_cos t]
  positivity

namespace SevenWork
private noncomputable def term (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ,t⟩ n).re

private theorem term_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    term σ t n = ArithmeticFunction.vonMangoldt n * Real.exp (-σ * Real.log n) *
      Real.cos (t * Real.log n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)).symm
  have hre : (Complex.log (n : ℂ)).re = Real.log (n : ℝ) := congrArg Complex.re hlog
  have him : (Complex.log (n : ℂ)).im = 0 := congrArg Complex.im hlog
  rw [term, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero hnC]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, hre, him, mul_comm, mul_assoc]

private theorem term_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (term σ t) (D σ t) := by
  have hs : 1 < (⟨σ,t⟩ : ℂ).re := hσ
  rw [D, logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

theorem term_nonneg (σ τ κ t : ℝ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (n : ℕ) :
    0 ≤ weightedSeven (fun y => term σ y n - κ * term τ y n) t := by
  by_cases hn : n = 0
  · subst n
    simp [weightedSeven, term]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hL := Real.log_nonneg hnR
  have hle : Real.exp (-τ * Real.log n) ≤ Real.exp (-σ * Real.log n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hστ) hL)
  have hkm : κ * Real.exp (-τ * Real.log n) ≤ Real.exp (-τ * Real.log n) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hκ
  have hp : 0 ≤ weightedSeven Real.cos (t * Real.log n) := seven_cos_nonneg _
  have hh := mul_nonneg (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    (sub_nonneg.mpr (hkm.trans hle))) hp
  apply le_trans hh
  apply le_of_eq
  simp [weightedSeven, term_factor _ _ hn, mul_assoc]
  ring

end SevenWork

/-- The positive degree-seven weight also applies to the difference of logarithmic derivatives. -/
theorem seven_contrast_nonneg {σ τ κ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (t : ℝ) :
    0 ≤ weightedSeven (fun y => D σ y - κ * D τ y) t := by
  have H (y : ℝ) : HasSum (fun n => SevenWork.term σ y n - κ * SevenWork.term τ y n) (D σ y - κ * D τ y) :=
    (SevenWork.term_sum hσ y).sub ((SevenWork.term_sum (hσ.trans_le hστ) y).mul_left κ)
  have hsum := (((((((((H 0).mul_left 7701558).add ((H t).mul_left 12654322)).add ((H (2*t)).mul_left 6737768)).add ((H (3*t)).mul_left 1884501)).add ((H (4*t)).mul_left 9234)).add ((H (5*t)).mul_left 3961)).add ((H (6*t)).mul_left 191568)).add ((H (7*t)).mul_left 97344))
  unfold weightedSeven
  rw [← hsum.tsum_eq]
  exact tsum_nonneg (SevenWork.term_nonneg σ τ κ t hστ hκ)

end MertensStechkin
end

section

namespace MertensStechkin

open Complex SchoenfeldRH

private theorem origin_log_two_pi : (1.835:ℝ) ≤ Real.log (2*Real.pi) := by
  have hπ : (2:ℝ)*3*(157/150) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)*3*(157/150)) hπ
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  have hδ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<157/150)
  norm_num at hδ
  linarith only [h,hδ,Real.log_two_gt_d9,Real.log_three_gt_d9]

/-- Upper sum for the first twenty terms after the pole-canceling zeroth term. -/
private theorem gauss_twenty :
    (∑ k ∈ Finset.range 20, (1/((k:ℝ)+2) - 1/((k:ℝ)+1+0.525))) ≤ -0.340 := by
  norm_num [Finset.sum_range_succ]

private theorem digamma_real_sharp {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 0.525) :
    (digamma (a:ℂ)).re + Real.eulerMascheroniConstant ≤ (1 - 1/a) - 0.340 := by
  let f (k : ℕ) := 1/((k:ℝ)+1) - 1/((k:ℝ)+a)
  have hsC := Complex.hasSum_re (P4.hasSum_digamma (w := (a:ℂ)) ha)
  have hs : HasSum f ((digamma (a:ℂ)).re + Real.eulerMascheroniConstant) := by
    convert hsC using 1
    · ext k
      rw [show 1/((k:ℂ)+1) - 1/((k:ℂ)+(a:ℂ)) = ((f k : ℝ):ℂ) by
        dsimp [f]; push_cast; rfl] <;> rfl
    · simp [digamma_one]
  have hneg (k : ℕ) : f k ≤ 0 := by
    have hk0 : 0 < (k:ℝ) + a := by have := k.cast_nonneg (α:=ℝ); linarith
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hk0 (by linarith only [ha']))
  have hh := sum_le_hasSum (Finset.range (20+1)) (f:=fun k => -f k) (fun k _ => neg_nonneg.mpr (hneg k)) hs.neg
  rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.sum_range_succ'] at hh
  have hterm (k : ℕ) : f (k+1) ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+1+0.525) := by
    have hk : 0 < (k:ℝ)+1+a := by have := k.cast_nonneg (α:=ℝ); linarith only [this,ha]
    have h := one_div_le_one_div_of_le hk (by linarith only [ha'] : (k:ℝ)+1+a ≤ (k:ℝ)+1+0.525)
    unfold f
    push_cast
    rw [show (k:ℝ)+1+1=k+2 by ring]
    linarith only [h]
  have ht := (Finset.sum_le_sum (s:=Finset.range 20) (fun k _ => hterm k)).trans gauss_twenty
  have hf : f 0 = 1-1/a := by simp [f]
  rw [hf] at hh
  linarith only [hh,ht]

/-- Unconditional real pole estimate in the interval used by the degree-seven polynomial. -/
theorem origin_sharp {σ : ℝ} (hs : 1 < σ) (hmax : σ ≤ 1.05) :
    D σ 0 ≤ 1/(σ-1) - 0.505 := by
  have h := MertensZeroRegion.zeta_pole_budget (s:=(σ:ℂ)) hs ∅
  have hg := digamma_real_sharp (a:=σ/2) (by linarith) (by linarith)
  have hrec (r : ℝ) : (1/(r:ℂ)).re = 1/r := by norm_cast
  rw [show (σ:ℂ)-1 = ((σ-1:ℝ):ℂ) by push_cast; rfl,
      show (σ:ℂ)/2 = ((σ/2:ℝ):ℂ) by push_cast; rfl,
      hrec σ,hrec (σ-1)] at h
  simp only [Finset.sum_empty, add_zero] at h
  rw [show 1/(σ/2)=2*(1/σ) by ring] at hg
  have hlog : Real.log (4*Real.pi) + Real.log Real.pi = 2*Real.log (2*Real.pi) := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_mul (by norm_num) Real.pi_pos.ne',
      show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num; ring
  unfold SchoenfeldRH.xiConst at h
  change (-logDeriv riemannZeta (σ:ℂ)).re ≤ _
  linarith only [h,hg,hlog,origin_log_two_pi]

/-- Sharp origin difference under a separate numerical floor on the second frequency. -/
theorem origin_difference_of_floor {σ τ : ℝ} (hs : 1 < σ) (hmax : σ ≤ 1.05)
    (hf : 0.95 ≤ D τ 0) : D σ 0 - weight * D τ 0 ≤ 1/(σ-1) - 0.929 := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)
  have hu : Real.sqrt 5 ≤ 2.237 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5), sq_nonneg (Real.sqrt 5-2.237)]
  have hw : (0.447:ℝ) ≤ weight := by
    unfold weight
    exact (le_div_iff₀ hp).mpr (by linarith only [hu])
  have h := mul_le_mul hw hf (by norm_num) weight_pos.le
  linarith only [origin_sharp hs hmax,h]

end MertensStechkin
end

section

namespace MertensStechkin

open Complex

private structure PrimePowerRow where
  prime : ℕ
  exponent : ℕ
  cubeUnits : ℕ
  bits : ℕ
  deriving DecidableEq

private def row : ℕ → PrimePowerRow
  | 2 => ⟨2,1,125,32⟩
  | 3 => ⟨3,1,144,50⟩
  | 4 => ⟨2,2,158,32⟩
  | 5 => ⟨5,1,170,74⟩
  | 7 => ⟨7,1,191,89⟩
  | 8 => ⟨2,3,200,32⟩
  | 9 => ⟨3,2,208,50⟩
  | 11 => ⟨11,1,222,110⟩
  | 13 => ⟨13,1,235,118⟩
  | 16 => ⟨2,4,251,32⟩
  | 17 => ⟨17,1,257,130⟩
  | 19 => ⟨19,1,266,135⟩
  | 23 => ⟨23,1,284,144⟩
  | 25 => ⟨5,2,292,74⟩
  | 27 => ⟨3,3,300,50⟩
  | 29 => ⟨29,1,307,155⟩
  | 31 => ⟨31,1,314,158⟩
  | 32 => ⟨2,5,317,32⟩
  | 37 => ⟨37,1,333,166⟩
  | 41 => ⟨41,1,344,171⟩
  | 43 => ⟨43,1,350,173⟩
  | 47 => ⟨47,1,360,177⟩
  | 49 => ⟨7,2,365,89⟩
  | 53 => ⟨53,1,375,183⟩
  | 59 => ⟨59,1,389,188⟩
  | 61 => ⟨61,1,393,189⟩
  | 64 => ⟨2,6,400,32⟩
  | 67 => ⟨67,1,406,194⟩
  | 71 => ⟨71,1,414,196⟩
  | 73 => ⟨73,1,417,198⟩
  | 79 => ⟨79,1,429,201⟩
  | 81 => ⟨3,4,432,50⟩
  | 83 => ⟨83,1,436,204⟩
  | 89 => ⟨89,1,446,207⟩
  | 97 => ⟨97,1,459,211⟩
  | 101 => ⟨101,1,465,213⟩
  | 103 => ⟨103,1,468,213⟩
  | 107 => ⟨107,1,474,215⟩
  | 109 => ⟨109,1,477,216⟩
  | 113 => ⟨113,1,483,218⟩
  | 121 => ⟨11,2,494,110⟩
  | 125 => ⟨5,3,500,74⟩
  | 127 => ⟨127,1,502,223⟩
  | 128 => ⟨2,7,503,32⟩
  | 131 => ⟨131,1,507,225⟩
  | 137 => ⟨137,1,515,227⟩
  | 139 => ⟨139,1,518,227⟩
  | 149 => ⟨149,1,530,231⟩
  | 151 => ⟨151,1,532,231⟩
  | 157 => ⟨157,1,539,233⟩
  | 163 => ⟨163,1,546,235⟩
  | 167 => ⟨167,1,550,236⟩
  | 169 => ⟨13,2,552,118⟩
  | 173 => ⟨173,1,557,237⟩
  | 179 => ⟨179,1,563,239⟩
  | 181 => ⟨181,1,565,239⟩
  | 191 => ⟨191,1,575,242⟩
  | 193 => ⟨193,1,577,242⟩
  | 197 => ⟨197,1,581,243⟩
  | 199 => ⟨199,1,583,244⟩
  | 211 => ⟨211,1,595,247⟩
  | 223 => ⟨223,1,606,249⟩
  | 227 => ⟨227,1,610,250⟩
  | 229 => ⟨229,1,611,250⟩
  | 233 => ⟨233,1,615,251⟩
  | 239 => ⟨239,1,620,252⟩
  | 241 => ⟨241,1,622,253⟩
  | 243 => ⟨3,5,624,50⟩
  | 251 => ⟨251,1,630,255⟩
  | _ => ⟨0,0,0,0⟩

private def weightQ (n : ℕ) : ℚ :=
  ((row n).bits : ℚ)*693/32000 * ((row n).cubeUnits/(100*(n:ℚ)^2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem table_valid : ∀ i : Fin 256, let v := row i
    v = ⟨0,0,0,0⟩ ∨ (v.prime.Prime ∧ v.exponent ≠ 0 ∧ v.prime^v.exponent = i.val ∧
      2^v.bits ≤ v.prime^32 ∧ v.cubeUnits^3 ≤ 100^3*i.val) := by decide +kernel

private def roundedQ (n : ℕ) : ℚ := (⌊weightQ n*10^8⌋ : ℤ)/(10^8:ℚ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem finite_floor : (98/100 : ℚ) ≤ ∑ n ∈ Finset.range 256, roundedQ n := by decide +kernel

private noncomputable def floorTerm (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ,t⟩ n).re

private theorem floorTerm_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    floorTerm σ t n = ArithmeticFunction.vonMangoldt n * Real.exp (-σ * Real.log n) *
      Real.cos (t * Real.log n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)).symm
  have hre : (Complex.log (n : ℂ)).re = Real.log (n : ℝ) := congrArg Complex.re hlog
  have him : (Complex.log (n : ℂ)).im = 0 := congrArg Complex.im hlog
  rw [floorTerm, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero hnC]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, hre, him, mul_comm, mul_assoc]

private theorem floorTerm_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (floorTerm σ t) (D σ t) := by
  have hs : 1 < (⟨σ,t⟩ : ℂ).re := hσ
  rw [D, logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

private theorem nonneg (τ : ℝ) (n : ℕ) : 0 ≤ floorTerm τ 0 n := by
  by_cases hn : n=0
  · subst n; simp [floorTerm]
  rw [floorTerm_factor _ _ hn]
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

private theorem row_le {τ : ℝ} (hτ : τ ≤ 5/3) {n : ℕ} (hn : n < 256) :
    (weightQ n : ℝ) ≤ floorTerm τ 0 n := by
  rcases table_valid ⟨n,hn⟩ with hz | ⟨hp,hk,he,hpow,hcube⟩
  · simpa [weightQ,hz] using nonneg τ n
  · let v := row n
    change v.prime^v.exponent = n at he
    have hn0 : n ≠ 0 := by rw [← he]; exact pow_ne_zero _ hp.ne_zero
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : 0 < (n:ℝ) := by linarith
    have hp0 := (show 0 < (v.prime:ℝ) by exact_mod_cast hp.pos)
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^v.bits)
      (by exact_mod_cast hpow : (2:ℝ)^v.bits ≤ (v.prime:ℝ)^32)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    have hbit := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : (0.693:ℝ) ≤ Real.log 2)
      (Nat.cast_nonneg (α:=ℝ) v.bits)
    have hbit' : (v.bits:ℝ)*693/32000 ≤ Real.log v.prime := by linarith only [hlog,hbit]
    have hc : (v.cubeUnits:ℝ)/100 ≤ Real.exp (Real.log n/3) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Real.exp_pos _).le
      rw [←Real.exp_nat_mul, show (3:ℕ)*(Real.log n/3) = Real.log n by push_cast; ring, Real.exp_log hnpos]
      have h' : (v.cubeUnits:ℝ)^3 ≤ 100^3*(n:ℝ) := by exact_mod_cast hcube
      norm_num only [div_pow] at *
      linarith only [h']
    have hτlog := mul_le_mul_of_nonneg_right hτ (Real.log_nonneg hn1)
    have hterm : (v.cubeUnits : ℝ)/(100*(n:ℝ)^2) ≤ Real.exp (-τ*Real.log n) := by
      rw [show (v.cubeUnits:ℝ)/(100*(n:ℝ)^2) = ((v.cubeUnits:ℝ)/100)/(n:ℝ)^2 by ring]
      apply (div_le_iff₀ (sq_pos_of_pos hnpos)).2
      apply hc.trans
      rw [←Real.exp_log hnpos] at ⊢
      simp only [Real.log_exp]
      rw [←Real.exp_nat_mul, ←Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hτlog]
    rw [floorTerm_factor _ _ hn0]
    have hΛ := ArithmeticFunction.vonMangoldt_apply_pow (n:=v.prime) hk
    rw [he, ArithmeticFunction.vonMangoldt_apply_prime hp] at hΛ
    rw [hΛ]
    simp only [zero_mul,Real.cos_zero,mul_one,weightQ]
    push_cast
    exact mul_le_mul hbit' hterm (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

/-- A finite lower estimate on the real logarithmic derivative at the Stechkin shift. -/
theorem shifted_D_floor {τ : ℝ} (ht : 1 < τ) (hτ : τ ≤ 5/3) : 0.98 ≤ D τ 0 := by
  have hq : (98/100:ℚ) ≤ ∑ n ∈ Finset.range 256, weightQ n := finite_floor.trans (Finset.sum_le_sum (fun n _ =>
    (div_le_iff₀ (by norm_num : 0<(10^8:ℚ))).2 (Int.floor_le _)))
  have hr := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hr
  calc (0.98:ℝ) ≤ ∑ n ∈ Finset.range 256, (weightQ n:ℝ) := by convert hr using 1 <;> norm_num
       _ ≤ _ := Finset.sum_le_sum (fun n hn => row_le hτ (Finset.mem_range.mp hn))
       _ ≤ _ := sum_le_hasSum (Finset.range 256) (fun n _ => nonneg τ n) (floorTerm_sum ht 0)

end MertensStechkin
end

section

namespace MertensStechkin

open Complex Real SchoenfeldRH

private theorem seven_log_two_pi_lower : (1.835:ℝ) ≤ Real.log (2*Real.pi) := by
  have hπ : (2:ℝ)*3*(157/150) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)*3*(157/150)) hπ
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  have hδ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<157/150)
  norm_num at hδ
  linarith only [h,hδ,Real.log_two_gt_d9,Real.log_three_gt_d9]

private theorem seven_weight_sharp_lower : (0.447:ℝ) ≤ weight := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)
  have hu : Real.sqrt 5 ≤ 2.237 := by nlinarith only [hs,sq_nonneg (Real.sqrt 5-2.237)]
  unfold weight
  exact (le_div_iff₀ hp).mpr (by linarith only [hu])

/-- Seven frequencies with the explicit real-axis Mangoldt saving and the log offsets retained. -/
theorem zeta_region_seven {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1)
    (hz : riemannZeta z = 0) (ht : 22500 ≤ |z.im|) :
    z.re ≤ 1-1/(9.76*(Real.log |z.im|-2.65)) := by
  let t := z.im
  let L := Real.log |t|-2.65
  have ht22500 : 22500 ≤ |t| := ht
  have htab : 0 < |t| := by linarith only [ht22500]
  have h10 : (10:ℝ) ≤ Real.log |t| := by
    apply (Real.le_log_iff_exp_le htab).2
    calc Real.exp 10 = Real.exp 1 ^ 10 := by norm_num
         _ ≤ (2.72:ℝ)^10 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
         _ ≤ 22500 := by norm_num
         _ ≤ _ := ht22500
  have hL : 7.35 ≤ L := by dsimp [L]; linarith only [h10]
  have hLp : 0 < L := by linarith only [hL]
  by_cases hb : z.re ≤ 1/2
  · have h : 1/(9.76*L) ≤ 1/2 := by apply (div_le_iff₀ (by positivity)).2; linarith only [hL]
    change z.re ≤ 1-1/(9.76*L)
    linarith only [hb,h]
  have hxi := (XiZetaOrder.zero_iff riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) z ⟨h₀,h₁⟩).mp hz
  let s := 1+1/(2.75*L)
  have hs : 1<s := by
    dsimp only [s]
    exact lt_add_of_pos_right _ (by positivity)
  have hs' : s ≤ 1.05 := by
    have h : 1/(2.75*L) ≤ 0.05 := (div_le_iff₀ (by positivity)).2 (by linarith only [hL])
    dsimp only [s]; linarith only [h]
  have hshift := shift_id hs
  have hst : s ≤ shift s := by
    by_contra! hh
    have hsq := mul_self_le_mul_self (by linarith [hshift.1] : 0 ≤ shift s) hh.le
    nlinarith only [hsq,hshift.1,hshift.2.1]
  have hτ : shift s ≤ 5/3 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2
    nlinarith only [hsq,hshift.2.1,mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ shift s + 2/3 by linarith only [hshift.1])]
  have hκ := weight_bounds
  have hw : 0 ≤ 1-weight := by linarith only [hκ.2]
  have hc (k : ℝ) (hk : 1 ≤ k) : completion s (k*t)-weight*completion (shift s) (k*t) ≤
      (1-weight)*(L+Real.log k+0.815)/2 + 18/22500^2 := by
    have hkp : 0 < k := by linarith only [hk]
    have habs : |k*t|=k*|t| := by rw [abs_mul,abs_of_pos hkp]
    have h22500 : 22500 ≤ |k*t| := by rw [habs]; exact ht22500.trans (le_mul_of_one_le_left htab.le hk)
    have hh := completion_difference hs.le (by linarith only [hs']) hshift.1.le (by linarith only [hτ]) weight_pos.le hκ.2 (by linarith only [h22500])
    have hlog : Real.log (|k*t|/(2*Real.pi)) ≤ L+Real.log k+0.815 := by
      rw [Real.log_div (by positivity : |k*t|≠0) (by positivity), habs, Real.log_mul hkp.ne' htab.ne']
      dsimp only [L]; linarith only [seven_log_two_pi_lower]
    have ht2 : (22500:ℝ)^2 ≤ (k*t)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤22500) h22500 2
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hw) (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht2))
  have hlow := shifted_D_floor hshift.1 hτ
  have h0 : contrast s 0 ≤ 1/(s-1)-0.929 := origin_difference_of_floor hs hs' (by linarith only [hlow])
  have hi := isolate_contrast hs hxi (lt_of_not_ge hb)
  change contrast s t + 1/(s-z.re) ≤ completion s t - weight*completion (shift s) t at hi
  have hc1 := hc 1 (by norm_num)
  simp only [one_mul,Real.log_one,add_zero] at hc1
  have h1 := hi.trans hc1
  have h2 := (contrast_bound hs (2*t)).trans (hc 2 (by norm_num))
  have h3 := (contrast_bound hs (3*t)).trans (hc 3 (by norm_num))
  have h4 := (contrast_bound hs (4*t)).trans (hc 4 (by norm_num))
  have h5 := (contrast_bound hs (5*t)).trans (hc 5 (by norm_num))
  have h6 := (contrast_bound hs (6*t)).trans (hc 6 (by norm_num))
  have h7 := (contrast_bound hs (7*t)).trans (hc 7 (by norm_num))
  have hpos : 0 ≤ weightedSeven (contrast s) t := seven_contrast_nonneg hs hst (by linarith only [hκ.2]) t
  unfold weightedSeven at hpos
  have h4log : Real.log 4 = 2*Real.log 2 := by simpa only [Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num] using Real.log_pow (2:ℝ) 2
  have h6log : Real.log 6 = Real.log 2+Real.log 3 := by rw [←Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h8log : Real.log 8 = 3*Real.log 2 := by simpa only [Nat.cast_ofNat, show (2:ℝ)^3 = 8 by norm_num] using Real.log_pow (2:ℝ) 3
  have h5log := Real.log_le_log (by norm_num : 0<(5:ℝ)) (by norm_num : (5:ℝ) ≤ 8)
  have h7log := Real.log_le_log (by norm_num : 0<(7:ℝ)) (by norm_num : (7:ℝ) ≤ 8)
  have hlogs : 6737768*Real.log 2 + 1884501*Real.log 3 + 9234*Real.log 4 + 3961*Real.log 5 + 191568*Real.log 6 + 97344*Real.log 7 ≤ 21578698*0.34 := by
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9,h4log,h5log,h6log,h7log,h8log]
  have hoff := mul_le_mul_of_nonneg_left hlogs hw
  have hcap := seven_weight_sharp_lower
  have hmain : 12654322*(1/(s-z.re)) ≤ 7701558*(1/(s-1)) + 21578698/2*((1-weight)*L) := by
    linarith only [hpos,h0,h1,h2,h3,h4,h5,h6,h7,hoff,hcap]
  have hinv : 1/(s-1)=2.75*L := by dsimp [s]; field_simp <;> ring
  rw [hinv] at hmain
  have hwl := mul_le_mul_of_nonneg_right seven_weight_sharp_lower hLp.le
  have hden : 0<s-z.re := by linarith only [hs,h₁]
  have hfinal : 12654322/(s-z.re) ≤ (7701558*2.75 + 21578698/2*0.553) * L := by
    rw [show 12654322/(s-z.re)=12654322*(1/(s-z.re)) by ring]
    linarith only [hmain,hwl]
  have hmul := (div_le_iff₀ hden).mp hfinal
  have hprod : (s-1)*L = 1/2.75 := by dsimp [s]; field_simp <;> ring
  have hu : 1/(9.76*L) ≤ 1-z.re := by
    apply (div_le_iff₀ (by positivity : 0<9.76*L)).2
    nlinarith only [hmul,hprod]
  change z.re ≤ 1-1/(9.76*L)
  linarith only [hu]

end MertensStechkin
end

section

namespace MertensE064

theorem newRegion : NewRegion :=
  fun _ h₀ h₁ hz ht => MertensStechkin.zeta_region_seven h₀ h₁ hz ht

end MertensE064

end

section

namespace WeightedSecondAbel
open Real MeasureTheory Filter Topology Asymptotics
open MertensHighPsi GoldbachMertensSource

private theorem elementary_size {t : ℝ} (ht : 2 ≤ t) :
    |r t| ≤ 8*t ∧ |Q t| ≤ 8*t^2 := by
  have htp : 0 < t := by linarith
  have hs := Real.sqrt_nonneg t
  have hrp := Real.sqrt_pos.mpr htp
  have hsq := Real.sq_sqrt htp.le
  have hslog : log t ≤ 2*sqrt t := by
    calc
      log t = log ((sqrt t)^2) := congrArg log hsq.symm
      _ = 2*log (sqrt t) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith only [log_le_sub_one_of_pos hrp]
  have hp : Chebyshev.psi t ≤ 7*t := by
    have h4 := log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    nlinarith only [Chebyshev.psi_le (by linarith : 1≤t),
      mul_le_mul_of_nonneg_right h4 htp.le, mul_le_mul_of_nonneg_left hslog hs, hsq]
  have h0 : integratedPsi 0 = 0 := by simp [integratedPsi]
  obtain ⟨lo,hi⟩ := secant_bounds (u:=0) le_rfl htp.le
  have hP0 : 0 ≤ integratedPsi t := by simpa [h0] using lo
  have hP1 : integratedPsi t ≤ t*Chebyshev.psi t := by simpa [h0] using hi
  constructor
  · unfold r
    apply abs_le.mpr
    constructor <;> linarith only [hp,Chebyshev.psi_nonneg t,htp]
  · unfold Q
    apply abs_le.mpr
    constructor <;> nlinarith only [hP0, hP1, sq_nonneg t, mul_le_mul_of_nonneg_left hp htp.le]

private theorem boundary :
    Tendsto (fun t => E₂Λ t - (r t*GoldbachMertensSum.w t + Q t*K t)) atTop (𝓝 0) := by
  have hzero : Tendsto E₂Λ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have hsmall : Tendsto (fun t => r t*GoldbachMertensSum.w t + Q t*K t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun t : ℝ => 24 / log t)
    · filter_upwards [eventually_ge_atTop (exp 2)] with t ht
      have ht2 : 2 ≤ t := by linarith only [ht, add_one_le_exp (2:ℝ)]
      have htp : 0 < t := by linarith
      have hl2 : 2 ≤ log t := by simpa using log_le_log (exp_pos 2) ht
      have hl : 0 < log t := by linarith
      obtain ⟨hr,hq⟩ := elementary_size ht2
      have hden : 0 ≤ GoldbachMertensSum.w t := by unfold GoldbachMertensSum.w; positivity
      have hk : 0 ≤ K t := by unfold K GoldbachMertensSum.g; positivity
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |r t| * GoldbachMertensSum.w t + |Q t| * K t := by
          simpa only [abs_mul,abs_of_nonneg hden,abs_of_nonneg hk] using
            abs_add_le (r t*GoldbachMertensSum.w t) (Q t*K t)
        _ ≤ 8*t*GoldbachMertensSum.w t + (8*t^2)*K t :=
          by linarith only [mul_le_mul_of_nonneg_right hr hden, mul_le_mul_of_nonneg_right hq hk]
        _ ≤ _ := by
          have ew : 8*t*GoldbachMertensSum.w t = 8/log t := by
            unfold GoldbachMertensSum.w; field_simp
          have ek : (8*t^2)*K t = 8*(log t+1)/(log t)^2 := by
            unfold K GoldbachMertensSum.g; field_simp
          rw [ew,ek]
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_right hl2 hl.le, hl2]
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(24:ℝ))).mul
        (Real.tendsto_log_atTop.inv_tendsto_atTop)
  simpa using hzero.sub hsmall

/-- Removal of the remote endpoint requires no convergence hypothesis on the
integral. Its improper limit is a consequence of the finite identity. -/
theorem integral_limit {a : ℝ} (ha : 2 ≤ a) :
    Tendsto (fun b => ∫ t in a..b, Q t*J t) atTop
      (𝓝 (E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)) := by
  have h : Tendsto (fun b => E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a -
      (E₂Λ b - (r b*GoldbachMertensSum.w b+Q b*K b))) atTop
      (𝓝 (E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)).sub boundary
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  linarith only [finite_identity ha hb]

theorem improper_identity {a : ℝ} (ha : 2 ≤ a)
    (hi : IntegrableOn (fun t => Q t*J t) (Set.Ioi a)) :
    E₂Λ a = r a*GoldbachMertensSum.w a + Q a*K a + ∫ t in Set.Ioi a, Q t*J t := by
  have ht := tendsto_nhds_unique (integral_limit ha)
    (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)
  linarith only [ht]

/-- A uniform one-sided bound on finite signed integrals passes to the endpoint. -/
theorem lower_of_integral_bound {a C : ℝ} (ha : 2 ≤ a)
    (hC : ∀ b : ℝ, a ≤ b → -C ≤ ∫ t in a..b, Q t*J t) :
    r a*GoldbachMertensSum.w a + Q a*K a - C ≤ E₂Λ a := by
  have hl := ge_of_tendsto (integral_limit ha)
    ((eventually_ge_atTop a).mono (fun b hb => hC b hb))
  linarith only [hl]

end WeightedSecondAbel

end

section

namespace MertensBox
open Real MeasureTheory Filter Set Topology
open scoped Interval
open MertensHighPsi WeightedSecondAbel GoldbachMertensSource

noncomputable def logKernel (u : ℝ) : ℝ := 2/u + 3/u^2 + 2/u^3
noncomputable def logRate (u : ℝ) : ℝ := exp (-u)*r (exp u) - 2*logQ u
noncomputable def logEnd (u : ℝ) : ℝ := logRate u + (3+1/u)*logQ u

private theorem unscale (u : ℝ) : exp (-2*u) = ((exp u)^2)⁻¹ := by
  rw [show -2*u=-(u+u) by ring,Real.exp_neg,Real.exp_add,pow_two]

private theorem fixed_sum_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (y-(n:ℝ))*ArithmeticFunction.vonMangoldt n)
      (Chebyshev.psi x) x := by
  change HasDerivAt _ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) _
  apply HasDerivAt.fun_sum
  intro n _
  simpa using (((hasDerivAt_id x).sub_const (n:ℝ)).mul_const (ArithmeticFunction.vonMangoldt n))

private theorem Q_derivative {x : ℝ} (hx : 0 < x) (hn : ∀ n : ℕ, x ≠ (n:ℝ)) :
    HasDerivAt Q (r x) x := by
  have hleft : (⌊x⌋₊:ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx.le) (Ne.symm (hn _))
  have hfloor : ∀ᶠ y in 𝓝 x, ⌊y⌋₊ = ⌊x⌋₊ := by
    filter_upwards [Ioi_mem_nhds hleft,Iio_mem_nhds (Nat.lt_floor_add_one x)] with y hy hy'
    exact (Nat.floor_eq_iff (by linarith only [Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊, (show (⌊x⌋₊:ℝ)<y from hy)])).2 ⟨hy.le,hy'⟩
  have hP : HasDerivAt integratedPsi (Chebyshev.psi x) x := by
    apply (fixed_sum_derivative x).congr_of_eventuallyEq
    filter_upwards [hfloor] with y hy
    simp only [integratedPsi,hy]
  have hs : HasDerivAt (fun t:ℝ => t^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp
  exact hP.sub hs

/-- Classical derivative at all points except the logarithms of natural
numbers, which are exactly the relevant possible jumps of psi. -/
theorem logQ_hasDerivAt {u : ℝ} (hn : ∀ n : ℕ, exp u ≠ (n:ℝ)) :
    HasDerivAt logQ (logRate u) u := by
  have hf := (Q_derivative (exp_pos u) hn).comp u (Real.hasDerivAt_exp u)
  have hg := (((hasDerivAt_id u).const_mul (-2)).exp)
  convert hg.mul hf using 1
  · rfl
  · dsimp [logRate,logQ]
    rw [unscale,Real.exp_neg]
    field_simp <;> ring

theorem logQ_hasDerivAt_ae : ∀ᵐ u : ℝ, HasDerivAt logQ (logRate u) u := by
  filter_upwards [(countable_range (fun n : ℕ => Real.log (n:ℝ))).ae_notMem volume] with u hu
  apply logQ_hasDerivAt
  intro n hn
  exact hu ⟨n,by change Real.log (n:ℝ) = u; rw [←hn,Real.log_exp]⟩

private theorem P_right {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt integratedPsi (Chebyshev.psi x) (Ioi x) x := by
  apply (fixed_sum_derivative x).hasDerivWithinAt.congr_of_eventuallyEq _ rfl
  have right : Ioi x ∈ 𝓝[>] x := self_mem_nhdsWithin
  have left : Iio ((⌊x⌋₊:ℝ)+1) ∈ 𝓝[>] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))
  filter_upwards [right,left] with y hy hy'
  have hfloor : ⌊y⌋₊ = ⌊x⌋₊ :=
    (Nat.floor_eq_iff (hx.trans hy.le)).2 ⟨(Nat.floor_le hx).trans hy.le,hy'⟩
  simp only [integratedPsi,hfloor]

/-- Right differentiation holds even when exp u is an integer. This form
permits interval integration by parts without any exceptional endpoints. -/
theorem logQ_right (u : ℝ) :
    HasDerivWithinAt logQ (logRate u) (Ioi u) u := by
  have hs : HasDerivAt (fun t:ℝ => t^2/2) (exp u) (exp u) := by
    convert ((hasDerivAt_id (exp u)).pow 2).div_const 2 using 1 <;> simp
  have hqr : HasDerivWithinAt Q (r (exp u)) (Ioi (exp u)) (exp u) :=
    (P_right (exp_pos u).le).sub hs.hasDerivWithinAt
  have hqe := hqr.comp u (Real.hasDerivAt_exp u).hasDerivWithinAt
    (show MapsTo exp (Ioi u) (Ioi (exp u)) from fun _ h => exp_lt_exp.mpr h)
  have hg := (((hasDerivAt_id u).const_mul (-2)).exp)
  convert hg.hasDerivWithinAt.mul hqe using 1
  · rfl
  · dsimp [logRate,logQ]
    rw [unscale,Real.exp_neg]
    field_simp <;> ring

theorem logEnd_eq {u : ℝ} (hu : 0 < u) :
    logEnd u = u*(r (exp u)*GoldbachMertensSum.w (exp u) + Q (exp u)*K (exp u)) := by
  unfold logEnd logRate logQ K GoldbachMertensSum.g GoldbachMertensSum.w
  rw [unscale,Real.exp_neg,Real.log_exp]
  field_simp [hu.ne',Real.exp_ne_zero] <;> ring

theorem log_substitution {u v : ℝ} (hu : Real.log 2 ≤ u) (huv : u ≤ v) :
    (∫ t in exp u..exp v, Q t*J t) =
      -(∫ s in u..v, logKernel s*logQ s) := by
  have h2 : 2 ≤ exp u := (Real.log_le_iff_le_exp (by norm_num)).mp hu
  have hpos : 0 < u := (log_pos (by norm_num : (1:ℝ) < 2)).trans_le hu
  let G := fun t : ℝ => Q t*J t
  have hG : ContinuousOn G (exp '' [[u,v]]) := by
    apply ((Q_cont (a:=exp u) (b:=exp v) (exp_pos u).le).mul (J_cont h2)).mono
    rintro _ ⟨s,hs,rfl⟩
    rw [uIcc_of_le huv] at hs
    exact ⟨exp_le_exp.mpr hs.1,exp_le_exp.mpr hs.2⟩
  have h := intervalIntegral.integral_comp_mul_deriv' (f:=exp) (f':=exp) (g:=G)
    (fun s _ => Real.hasDerivAt_exp s) Real.continuous_exp.continuousOn hG
  change (∫ s in u..v, (G ∘ exp) s*exp s) = (∫ t in exp u..exp v, Q t*J t) at h
  rw [←h,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  have hp : 0 < s := hpos.trans_le ((uIcc_of_le huv ▸ hs).1)
  dsimp only [G,Function.comp_apply,logQ,logKernel,J]
  rw [unscale,Real.log_exp]
  field_simp [hp.ne',Real.exp_ne_zero] <;> ring

/-- Every finite endpoint is allowed, including prime-power jumps. -/
theorem finite_log_abel {u v : ℝ} (hu : Real.log 2 ≤ u) (huv : u ≤ v) :
    E₂Λ (exp u) = E₂Λ (exp v) + logEnd u/u - logEnd v/v -
      ∫ s in u..v, logKernel s*logQ s := by
  have h2 : 2 ≤ exp u := (Real.log_le_iff_le_exp (by norm_num)).mp hu
  have up : 0 < u := (log_pos (by norm_num : (1:ℝ)<2)).trans_le hu
  have vp := up.trans_le huv
  have h := finite_identity h2 (Real.exp_le_exp.mpr huv)
  rw [log_substitution hu huv] at h
  rw [logEnd_eq up,logEnd_eq vp]
  field_simp [up.ne',vp.ne'] <;> linarith only [h]

/-- The signed tail converges as an improper limit with no integrability
hypothesis. Its limit is fixed by the original signed Abel identity. -/
theorem log_abel_limit {u : ℝ} (hu : Real.log 2 ≤ u) :
    Tendsto (fun v => ∫ s in u..v, logKernel s*logQ s) atTop
      (𝓝 (logEnd u/u - E₂Λ (exp u))) := by
  have h2 : 2 ≤ exp u := (Real.log_le_iff_le_exp (by norm_num)).mp hu
  have up : 0 < u := (log_pos (by norm_num : (1:ℝ)<2)).trans_le hu
  have h := ((integral_limit h2).comp Real.tendsto_exp_atTop).neg
  have he : -(E₂Λ (exp u)-r (exp u)*GoldbachMertensSum.w (exp u)-Q (exp u)*K (exp u)) =
      logEnd u/u-E₂Λ (exp u) := by rw [logEnd_eq up]; field_simp [up.ne']; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop u] with v hv
  change -(∫ t in exp u..exp v, Q t*J t) = _
  rw [log_substitution hu hv,neg_neg]

end MertensBox

end

section

section
namespace MertensBox
open Real MeasureTheory Set
open scoped Interval

/-- Uniform in the upper endpoint. Taking the limit at infinity is then
legitimate under the summable inverse-cubic zero weight. -/
theorem oscillatory_interval {u v : ℝ} (huv : u ≤ v) (w : ℂ)
    (hre : w.re ≤ 0) (him : 0 < |w.im|) (c dc : ℝ → ℝ)
    (hd : ∀ t ∈ Icc u v, HasDerivAt c (dc t) t)
    (hcont : ContinuousOn dc (Icc u v))
    (hpos : ∀ t ∈ Icc u v, 0 ≤ c t) (hneg : ∀ t ∈ Icc u v, dc t ≤ 0) :
    ‖∫ t in u..v, (c t : ℂ) * Complex.exp (w*(t:ℂ))‖ ≤
      2*exp (w.re*u)*c u/|w.im| := by
  let E := fun t : ℝ => Complex.exp (w*(t:ℂ))
  let M := exp (w.re*u)
  have hM : 0 ≤ M := (exp_pos _).le
  have hu : u∈Icc u v := ⟨le_rfl,huv⟩
  have hv : v∈Icc u v := ⟨huv,le_rfl⟩
  have hE (t : ℝ) : HasDerivAt E (w*E t) t := by
    have hi := (((hasDerivAt_id t).ofReal_comp).const_mul w).cexp
    simpa [E, mul_comm] using hi
  have hec : Continuous E := continuous_iff_continuousAt.mpr (fun t => (hE t).continuousAt)
  have hEn {t : ℝ} (ht : u ≤ t) : ‖E t‖ ≤ M := by
    change ‖Complex.exp (w*(t:ℂ))‖ ≤ exp (w.re*u)
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht hre)
  have hc : ContinuousOn c (Icc u v) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcC : ContinuousOn (fun t => (c t:ℂ)) [[u,v]] := by
    rw [uIcc_of_le huv]
    exact Complex.continuous_ofReal.comp_continuousOn hc
  have hdcC : IntervalIntegrable (fun t => (dc t:ℂ)) volume u v :=
    (Complex.continuous_ofReal.comp_continuousOn hcont).intervalIntegrable_of_Icc huv
  have hdc : IntervalIntegrable dc volume u v := hcont.intervalIntegrable_of_Icc huv
  have hWE : IntervalIntegrable (fun t => w*E t) volume u v := (continuous_const.mul hec).intervalIntegrable _ _
  have hby := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hcC hec.continuousOn (fun t ht => (hd t (by simpa [min_eq_left huv,max_eq_right huv] using
      (show min u v ≤ t ∧ t ≤ max u v from ⟨ht.1.le,ht.2.le⟩))).ofReal_comp)
    (fun t _ => hE t) hdcC hWE
  simp_rw [show ∀ t : ℝ, (c t:ℂ)*(w*E t)=w*((c t:ℂ)*E t) from fun t => by ring] at hby
  rw [intervalIntegral.integral_const_mul] at hby
  have hdcint : (∫ t in u..v, dc t) = c v-c u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le huv] using hd) hdc
  have hcI : ‖∫ t in u..v, (dc t : ℂ)*E t‖ ≤ M*(c u-c v) := by
    calc _ ≤ ∫ t in u..v, M*(-dc t) := intervalIntegral.norm_integral_le_of_norm_le huv
           (Filter.Eventually.of_forall (fun t ht => by
             have ht' : t∈Icc u v := ⟨ht.1.le,ht.2⟩
             rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (hneg t ht')]
             simpa [mul_comm] using mul_le_mul_of_nonneg_left (hEn ht.1.le) (neg_nonneg.mpr (hneg t ht'))))
           (hdc.neg.const_mul M)
         _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hdcint]; ring
  have endp (t : ℝ) (ht : t∈Icc u v) : ‖(c t : ℂ)*E t‖ ≤ c t*M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos t ht)]
    exact mul_le_mul_of_nonneg_left (hEn ht.1) (hpos t ht)
  let I := ∫ t in u..v, (c t : ℂ)*E t
  change w*I = _ at hby
  have h1 : ‖w*I‖ ≤ (c v*M+c u*M)+M*(c u-c v) := by
    rw [hby]
    exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add (endp v hv) (endp u hu))) hcI)
  rw [norm_mul] at h1
  change ‖I‖ ≤ 2*M*c u/|w.im|
  apply (le_div_iff₀ him).mpr
  have h2 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (norm_nonneg I)
  linarith only [h1,h2]

noncomputable abbrev abelCoeff (t : ℝ) : ℝ := 2/t+3/t^2+2/t^3

theorem signed_abel_frequency {u v : ℝ} (hu : 99 ≤ u) (huv : u ≤ v) (w : ℂ)
    (hre : w.re ≤ 0) (him : 0 < |w.im|) :
    u*‖∫ t in u..v, (abelCoeff t : ℂ)*Complex.exp (w*(t:ℂ))‖ ≤
        4.1*exp (w.re*u)/|w.im| := by
  let dc := fun t : ℝ => -2/t^2-6/t^3-6/t^4
  have tp {t : ℝ} (ht : t∈Icc u v) : 0 < t := by linarith [ht.1]
  have hh := oscillatory_interval huv w hre him abelCoeff dc (fun t ht => by
    have h := tp ht
    have d1 := (hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id t) h.ne'
    have d2 := (hasDerivAt_const t (3:ℝ)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 h.ne')
    have d3 := (hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id t).pow 3) (pow_ne_zero 3 h.ne')
    convert (d1.add d2).add d3 using 1
    all_goals first | rfl | (try dsimp [dc,abelCoeff]; field_simp [h.ne'] <;> ring))
    (fun t ht => by
      have hp := tp ht
      apply ContinuousAt.continuousWithinAt
      dsimp [dc]; fun_prop (disch := positivity))
    (fun t ht => by have hp := tp ht; unfold abelCoeff; positivity)
    (fun t ht => by
      have hp := tp ht
      dsimp [dc]
      have h2 : 0 ≤ 2/t^2 := by positivity
      have h3 : 0 ≤ 6/t^3 := by positivity
      have h4 : 0 ≤ 6/t^4 := by positivity
      rw [neg_div]
      linarith only [h2,h3,h4])
  have hfac : 2*u*abelCoeff u ≤ 4.1 := by
    have hp : 0 < u := by linarith
    unfold abelCoeff
    field_simp
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu) hp.le]
  apply (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ u)).trans
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ him.le
  linarith only [mul_le_mul_of_nonneg_right hfac (exp_pos (w.re*u)).le]

end MertensBox
end
end

section

namespace MertensBox
open Real MeasureTheory Filter Set Topology
open scoped Interval

noncomputable def geom (z : CriticalZero) (t : ℝ) : ℂ :=
  (logKernel t : ℂ)*spectralTerm t z

theorem kernel_nonneg {t : ℝ} (ht : 0<t) : 0 ≤ logKernel t := by unfold logKernel; positivity

theorem kernel_weight {u t : ℝ} (hu : 99≤u) (hut : u≤t) : u*logKernel t ≤ 2.04 := by
  have hp : 0<t := by linarith
  apply (mul_le_mul_of_nonneg_right hut (kernel_nonneg hp)).trans
  have he : t*logKernel t = 2+3/t+2/t^2 := by unfold logKernel; field_simp <;> ring
  rw [he]; field_simp
  have ht := hu.trans hut
  nlinarith only [ht,mul_le_mul_of_nonneg_right ht hp.le]

private theorem kernel_le_one {t : ℝ} (ht : 99≤t) : logKernel t ≤ 1 := by
  have h := kernel_weight ht le_rfl
  have hn := kernel_nonneg (by linarith : 0<t)
  nlinarith only [mul_le_mul_of_nonneg_right ht hn,h]

theorem kernel_cont {u v : ℝ} (hu : 99≤u) : ContinuousOn logKernel (Icc u v) := by
  intro t ht
  have hn : t ≠ 0 := by linarith only [ht.1,hu]
  unfold logKernel
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := first | assumption | exact pow_ne_zero _ hn))

theorem term_cont (z : CriticalZero) : Continuous (fun t => spectralTerm t z) := by
  simp only [spectralTerm_eq]
  fun_prop

theorem sum_cont {u v : ℝ} (hu : 0≤u) :
    ContinuousOn (fun t => ∑' z,spectralTerm t z) (Icc u v) :=
  continuousOn_tsum (fun z => (term_cont z).continuousOn) mass_summable
    (fun z t ht => norm_term_mass (hu.trans ht.1) z)

theorem geom_cont {u v : ℝ} (hu : 99≤u) (z : CriticalZero) : ContinuousOn (geom z) (Icc u v) :=
  (Complex.continuous_ofReal.comp_continuousOn (kernel_cont hu)).mul (term_cont z).continuousOn

private theorem geom_major {t : ℝ} (ht : 99≤t) (z : CriticalZero) : ‖geom z t‖ ≤ mass z := by
  have hp : 0<t := by linarith
  rw [geom, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg hp)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one ht)).trans (norm_term_mass hp.le z)

/-- Interchange with an arbitrary integrable complex test on a finite
interval. In particular piecewise first derivatives are allowed. -/
theorem spectral_swap_test {u v : ℝ} (hu : 0≤u) (huv : u≤v) (g : ℝ→ℂ)
    (hg : IntervalIntegrable g volume u v) :
    (∫ t in u..v, g t*(∑' z,spectralTerm t z)) =
      ∑' z, ∫ t in u..v, g t*spectralTerm t z := by
  letI := critical_countable
  let F := fun (z : CriticalZero) (t : ℝ) => g t*spectralTerm t z
  have hi (z : CriticalZero) : IntervalIntegrable (F z) volume u v :=
    hg.mul_continuousOn (term_cont z).continuousOn
  have hnorm (z : CriticalZero) :
      (∫ t in Ioc u v, ‖F z t‖) ≤ (∫ t in u..v, ‖g t‖)*mass z := by
    rw [← intervalIntegral.integral_of_le huv]
    calc _ ≤ ∫ t in u..v, ‖g t‖*mass z := by
           apply intervalIntegral.integral_mono_on huv (hi z).norm (hg.norm.mul_const _)
           intro t ht
           exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left
             (norm_term_mass (hu.trans ht.1) z) (norm_nonneg _))
         _ = _ := intervalIntegral.integral_mul_const _ _
  have hs := (mass_summable.mul_left (∫ t in u..v, ‖g t‖)).of_nonneg_of_le
    (fun z => integral_nonneg (fun t => norm_nonneg (F z t))) hnorm
  have h := integral_tsum_of_summable_integral_norm
    (μ:=volume.restrict (Ioc u v)) (F:=F)
    (fun z => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (hi z)) hs
  simp_rw [intervalIntegral.integral_of_le huv]
  change _ = ∑' z, ∫ t in Ioc u v, F z t
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ fun t => (tsum_mul_left.symm : g t*(∑' z,spectralTerm t z) =
      ∑' z,g t*spectralTerm t z)

theorem spectral_series_swap {u v : ℝ} (hu : 99≤u) (huv : u≤v) :
    (∫ t in u..v, (logKernel t : ℂ)*(∑' z,spectralTerm t z)) =
      ∑' z, ∫ t in u..v, geom z t :=
  spectral_swap_test (by linarith) huv (fun t=>(logKernel t:ℂ))
    ((Complex.continuous_ofReal.comp_continuousOn (kernel_cont hu)).intervalIntegrable_of_Icc huv)

theorem norm_summable {u v : ℝ} (hu : 99≤u) (huv : u≤v) :
    Summable (fun z => ‖∫ t in u..v, geom z t‖) := by
  apply (mass_summable.mul_left (v-u)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  calc
    _ ≤ ∫ t in u..v, mass z := by
      apply intervalIntegral.norm_integral_le_of_norm_le huv _ intervalIntegrable_const
      filter_upwards with t ht
      exact geom_major (hu.trans ht.1.le) z
    _ = _ := by simp [intervalIntegral.integral_const]

theorem frequency_term {u v : ℝ} (hu : 99≤u) (huv : u≤v) (z : CriticalZero) :
    u*‖∫ t in u..v, geom z t‖ ≤ mass z*(4.1*exp ((z.val.re-1)*u)/|z.val.im|) := by
  have hp := (show (0:ℝ)<6 by norm_num).trans (ordinate_gt_six z)
  have h := signed_abel_frequency hu huv (z.val-1)
    (by simpa using sub_nonpos.mpr z.property.2.1.le) (by simpa using hp)
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
  have he (t : ℝ) : geom z t =
      amp z*((abelCoeff t:ℂ)*Complex.exp ((z.val-1)*(t:ℂ))) := by
    unfold geom
    rw [spectralTerm_eq]
    change _ * (amp z*_) = amp z*((logKernel t:ℂ)*_)
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,norm_mul,←mul_assoc,mul_comm u, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amp_le z) (by positivity))

theorem integrated_spectral_norm {u v : ℝ} (hu : 99≤u) (huv : u≤v) (box : BoxHyp) :
    u*‖∫ t in u..v, (logKernel t : ℂ)*(∑' z,spectralTerm t z)‖ ≤
      4.1*(5*exp (-u/5)/6 + (42/boxHeight)/boxHeight) := by
  have hp : 0<u := by linarith
  let A := 4.1*exp (-u/5)/6
  let B : ℝ := 4.1/boxHeight
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by norm_num [B,boxHeight]
  let I := fun z => ∫ t in u..v,geom z t
  have hmajor (z : CriticalZero) : u*‖I z‖ ≤ A*mass z+B*highMass z := by
    apply (frequency_term hu huv z).trans
    have hg := ordinate_gt_six z
    have hn := mass_nonneg z
    by_cases hz : boxHeight < |z.val.im|
    · rw [highMass,if_pos hz]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hA hn))
      rw [mul_comm B]
      apply mul_le_mul_of_nonneg_left _ hn
      apply div_le_div₀ (by norm_num) _ (by norm_num [boxHeight]) hz.le
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr z.property.2.1.le) hp.le)
      linarith only [he]
    · rw [highMass,if_neg hz,mul_zero,add_zero,mul_comm A]
      apply mul_le_mul_of_nonneg_left _ hn
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (low_exp hp.le box (le_of_not_gt hz)) (by norm_num)) (by norm_num) hg.le
  have hsum := norm_summable hu huv
  change Summable (fun z => ‖I z‖) at hsum
  have hbd := (hsum.mul_left u).tsum_le_tsum hmajor
    ((mass_summable.mul_left A).add (highMass_summable.mul_left B))
  rw [(mass_summable.mul_left A).tsum_add (highMass_summable.mul_left B),tsum_mul_left,tsum_mul_left,
    tsum_mul_left] at hbd
  rw [spectral_series_swap hu huv]
  calc
    _ ≤ u*(∑' z,‖I z‖) := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) hp.le
    _ ≤ A*(∑' z,mass z)+B*(∑' z,highMass z) := hbd
    _ ≤ A*5+B*(42/boxHeight) :=
      by linarith only [mul_le_mul_of_nonneg_left mass_total hA, mul_le_mul_of_nonneg_left highMass_total hB]
    _ = _ := by dsimp [A,B]; ring

end MertensBox

end

section

namespace MertensBox
open Real MeasureTheory Set Topology
open scoped Interval
open WeightedSecondAbel

theorem logQ_continuous : Continuous logQ := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hc : ContinuousAt Q (exp u) :=
    (Q_cont (a:=0) (b:=exp u+1) (by norm_num)).continuousAt
      (Icc_mem_nhds (exp_pos u) (by linarith))
  have hp : ContinuousAt (fun s : ℝ => exp (-2*s)) u := by fun_prop
  exact hp.mul (hc.comp Real.continuous_exp.continuousAt)

theorem logRate_integrable (s t : ℝ) : IntervalIntegrable logRate volume s t := by
  have hm : Monotone (fun u : ℝ => Chebyshev.psi (exp u)) := Chebyshev.psi_mono.comp Real.exp_monotone
  have hr := (hm.intervalIntegrable (μ:=volume) (a:=s) (b:=t)).sub
    (Real.continuous_exp.intervalIntegrable s t)
  have hw : Continuous (fun u : ℝ => exp (-u)) := by fun_prop
  exact (hr.continuousOn_mul hw.continuousOn).sub ((logQ_continuous.intervalIntegrable s t).const_mul 2)

theorem logRate_integral {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, logRate u) = logQ t-logQ s :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst logQ_continuous.continuousOn
    (fun u _ => logQ_right u) (logRate_integrable s t)

/-- Test the derivative against an arbitrary continuous, piecewise-smooth
kernel. Right derivatives are sufficient, even at integer exp endpoints. -/
theorem logRate_test {s t : ℝ} (P dP : ℝ → ℝ)
    (hP : ContinuousOn P [[s,t]])
    (hder : ∀ u ∈ Ioo (min s t) (max s t), HasDerivWithinAt P (dP u) (Ioi u) u)
    (hint : IntervalIntegrable dP volume s t) :
    (∫ u in s..t, P u * logRate u) =
      P t*logQ t - P s*logQ s - ∫ u in s..t, dP u * logQ u :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hP
    logQ_continuous.continuousOn hder (fun u _ => logQ_right u) hint (logRate_integrable s t)

/-- This is the precise form needed to move the derivative off the unknown
spectral remainder before expanding it. -/
theorem logarithmic_smoothing_by_parts {s t : ℝ} (P dP : ℝ → ℝ)
    (hP : ContinuousOn P [[s,t]]) (hs : P s = 0) (ht : P t = 0)
    (hder : ∀ u ∈ Ioo (min s t) (max s t), HasDerivWithinAt P (dP u) (Ioi u) u)
    (hint : IntervalIntegrable dP volume s t) :
    (∫ u in s..t, P u * (logRate u+3*logQ u)) =
      ∫ u in s..t, (3*P u-dP u)*logQ u := by
  have h := logRate_test P dP hP hder hint
  rw [ht,hs,zero_mul,zero_sub] at h
  have hI := (logRate_integrable s t).continuousOn_mul hP
  have hQ : IntervalIntegrable (fun u => P u*logQ u) volume s t :=
    (logQ_continuous.intervalIntegrable s t).continuousOn_mul hP
  have hJ : IntervalIntegrable (fun u => dP u*logQ u) volume s t :=
    hint.mul_continuousOn logQ_continuous.continuousOn
  simp_rw [show ∀ u, P u*(logRate u+3*logQ u) =
      P u*logRate u+3*(P u*logQ u) from fun u => by ring,
    show ∀ u, (3*P u-dP u)*logQ u = 3*(P u*logQ u)-dP u*logQ u from fun u => by ring]
  rw [intervalIntegral.integral_add hI (hQ.const_mul 3),
      intervalIntegral.integral_sub (hQ.const_mul 3) hJ]
  linarith only [h]

end MertensBox
end

section

namespace MertensBox
open Real MeasureTheory Filter Set Topology
open GoldbachMertensSource

theorem remainder_cont {u v : ℝ} (hu : 0≤u) : ContinuousOn logRemainder (Icc u v) :=
  logQ_continuous.continuousOn.add (Complex.continuous_re.comp_continuousOn (sum_cont hu))

private theorem exp_integral {u v : ℝ} : (∫ t in u..v, exp (-t)) = exp (-u)-exp (-v) := by
  rw [intervalIntegral.integral_comp_neg,integral_exp]

/-- The non-spectral remainder in the integrated explicit formula is absolutely
integrable with an exponentially small bound on every finite tail. -/
theorem remainder_weighted {u v : ℝ} (hu : 99≤u) (huv : u≤v) :
    u*|∫ t in u..v, logKernel t*logRemainder t| ≤ 8.4*exp (-u) := by
  have up : 0<u := by linarith
  have he (t : ℝ) (ht : t∈Ioc u v) :
      |u*(logKernel t*logRemainder t)| ≤ 8.16*exp (-t) := by
    have hp := up.trans ht.1
    have hlo : log 2≤t := by linarith only [ht.1,hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hq := (log_expansion hlo).2.2
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg up.le (kernel_nonneg hp))]
    calc
      _ ≤ (2.04:ℝ)*(4*exp (-t)) := mul_le_mul (kernel_weight hu ht.1.le) hq (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ = ‖∫ t in u..v,u*(logKernel t*logRemainder t)‖ := by
      rw [intervalIntegral.integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos up]
    _ ≤ ∫ t in u..v, 8.16*exp (-t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le huv _ ((show Continuous
        (fun t : ℝ => (8.16:ℝ)*exp (-t)) by fun_prop).intervalIntegrable u v)
      filter_upwards with t ht
      simpa only [Real.norm_eq_abs] using he t ht
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul,exp_integral]; nlinarith only [exp_pos (-v),exp_pos (-u)]

noncomputable def tailBudget (u : ℝ) : ℝ :=
  4.1*(5*exp (-u/5)/6 + (42/boxHeight)/boxHeight) + 8.4*exp (-u)

theorem finite_signed_tail_of_bound {u v B : ℝ} (hu : 99≤u) (huv : u≤v)
    (hspectral : u*‖∫ t in u..v, (logKernel t:ℂ)*(∑' z,spectralTerm t z)‖ ≤ B) :
    u*|∫ t in u..v, logKernel t*logQ t| ≤ B + 8.4*exp (-u) := by
  have up : 0<u := by linarith
  let S := fun t : ℝ => ∑' z,spectralTerm t z
  let F := fun t : ℝ => (logKernel t : ℂ)*S t
  have Scont : ContinuousOn S (Icc u v) := sum_cont up.le
  have Fcont : ContinuousOn F (Icc u v) :=
    (Complex.continuous_ofReal.comp_continuousOn (kernel_cont hu)).mul Scont
  have re_integral : (∫ t in u..v, F t).re = ∫ t in u..v, logKernel t * (S t).re := by
    simp_rw [intervalIntegral.integral_of_le huv]
    have hi : IntegrableOn F (Ioc u v) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (Fcont.intervalIntegrable_of_Icc huv)
    simpa only [RCLike.re_eq_complex_re,F,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using (integral_re hi).symm
  have hR : IntervalIntegrable (fun t => logKernel t*logRemainder t) volume u v :=
    ((kernel_cont hu).mul (remainder_cont up.le)).intervalIntegrable_of_Icc huv
  have hS : IntervalIntegrable (fun t => logKernel t*(S t).re) volume u v :=
    ((kernel_cont hu).mul (Complex.continuous_re.comp_continuousOn Scont)).intervalIntegrable_of_Icc huv
  have eq : (∫ t in u..v, logKernel t*logQ t) = (∫ t in u..v, logKernel t*logRemainder t) -
      (∫ t in u..v, F t).re := by
    rw [re_integral,← intervalIntegral.integral_sub hR hS]
    apply intervalIntegral.integral_congr
    intro t _
    change logKernel t * logQ t = logKernel t * (logQ t+(S t).re)-logKernel t*(S t).re
    ring
  rw [eq]
  have hspec := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (∫ t in u..v, F t)) up.le).trans
    hspectral
  calc
    _ ≤ u*(|∫ t in u..v,logKernel t*logRemainder t| + |(∫ t in u..v,F t).re|) := by
      apply mul_le_mul_of_nonneg_left _ up.le
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (∫ t in u..v,logKernel t*logRemainder t) 0 (∫ t in u..v,F t).re)
    _ ≤ B + 8.4*exp (-u) := by
      linarith only [remainder_weighted hu huv,hspec]

theorem finite_signed_tail {u v : ℝ} (hu : 99≤u) (huv : u≤v) (box : BoxHyp) :
    u*|∫ t in u..v, logKernel t*logQ t| ≤ tailBudget u :=
  finite_signed_tail_of_bound hu huv (integrated_spectral_norm hu huv box)

/-- Uniform finite-endpoint estimation together with the separately proved
signed Abel limit. No absolute-convergence premise on the improper integral. -/
theorem infinite_signed_tail {u : ℝ} (hu : 99≤u) (box : BoxHyp) :
    u*|logEnd u/u-E₂Λ (exp u)| ≤ tailBudget u := by
  have hlog : log 2 ≤ u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (tendsto_const_nhds (x:=u)).mul (log_abel_limit hlog).abs
  exact le_of_tendsto h ((eventually_ge_atTop u).mono (fun v hv => finite_signed_tail hu hv box))

theorem abs_logQ_div {u : ℝ} (hu : 99≤u) (box : BoxHyp) :
    |logQ u/u| ≤ (4*exp (-u)+5*exp (-u/5)+42/boxHeight)/u := by
  have up : 0<u := by linarith
  rw [abs_div,abs_of_pos up]
  exact div_le_div_of_nonneg_right (abs_logQ hu box) up.le

theorem signed_abel_lower_of_bounds {u P B : ℝ} (hu : 99≤u)
    (hpoint : |logQ u/u| ≤ P) (htail : u*|logEnd u/u-E₂Λ (exp u)| ≤ B) :
    logRate u + 3*logQ u - (P+B) ≤ u*E₂Λ (exp u) := by
  have up : 0<u := by linarith
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (logEnd u/u-E₂Λ (exp u))) up.le).trans htail
  have he : u*(logEnd u/u-E₂Λ (exp u)) =
      logRate u+3*logQ u+logQ u/u-u*E₂Λ (exp u) := by
    unfold logEnd; field_simp; ring
  rw [he] at hh
  linarith only [(abs_le.mp hpoint).1,hh]

theorem signed_abel_lower {u : ℝ} (hu : 99≤u) (box : BoxHyp) :
    logRate u+3*logQ u -
      ((4*exp (-u)+5*exp (-u/5)+42/boxHeight)/u + tailBudget u) ≤
      u*E₂Λ (exp u) :=
  signed_abel_lower_of_bounds hu (abs_logQ_div hu box) (infinite_signed_tail hu box)

end MertensBox

end

section

namespace MertensBox
open Real MeasureTheory Filter Topology
open GoldbachMertensSource

/-- Each zero keeps its own exponential damping; no division into low and
high ordinates is necessary for these two nonnegative series. -/
noncomputable def damp (u : ℝ) (z : CriticalZero) : ℝ :=
  mass z * exp ((z.val.re-1)*u)
noncomputable def osc (u : ℝ) (z : CriticalZero) : ℝ :=
  damp u z / |z.val.im|

theorem damp_nonneg (u : ℝ) (z : CriticalZero) : 0≤damp u z :=
  mul_nonneg (mass_nonneg z) (exp_pos _).le

theorem damp_summable {u : ℝ} (hu : 0≤u) : Summable (damp u) := by
  apply mass_summable.of_nonneg_of_le (damp_nonneg u)
  intro z
  exact mul_le_of_le_one_right (mass_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.property.2.1.le) hu))

theorem osc_summable {u : ℝ} (hu : 0≤u) : Summable (osc u) := by
  apply (damp_summable hu).of_nonneg_of_le (fun z => div_nonneg (damp_nonneg _ _) (abs_nonneg _))
  intro z
  exact div_le_self (damp_nonneg _ _) (by linarith only [ordinate_gt_six z])

theorem abs_logQ_weights {u : ℝ} (hu : 99≤u) :
    |logQ u| ≤ 4*exp (-u)+∑' z, damp u z := by
  have hu2 : log 2≤u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hds := damp_summable (by linarith : 0≤u)
  have hm (z : CriticalZero) : ‖spectralTerm u z‖ ≤ damp u z := by
    rw [norm_term_factor]
    exact mul_le_mul_of_nonneg_right (amp_le z) (exp_pos _).le
  have hn := hds.of_nonneg_of_le (fun z => norm_nonneg _) hm
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hm hds)
  obtain ⟨_,hq,hr⟩ := log_expansion hu2
  rw [hq]
  calc
    _ ≤ |(∑' z,spectralTerm u z).re|+|logRemainder u| := by
      simpa only [abs_neg] using abs_add_le (-(∑' z,spectralTerm u z).re) (logRemainder u)
    _ ≤ _ := by linarith only [Complex.abs_re_le_norm (∑' z,spectralTerm u z), hsum,hr]

theorem spectral_norm_weights {u v : ℝ} (hu : 99≤u) (huv : u≤v) :
    u*‖∫ t in u..v,(logKernel t:ℂ)*(∑' z,spectralTerm t z)‖ ≤ 4.1*∑' z, osc u z := by
  have up : 0≤u := by linarith
  let I := fun z => ∫ t in u..v,geom z t
  have hm (z : CriticalZero) : u*‖I z‖ ≤ 4.1*osc u z := by
    apply (frequency_term hu huv z).trans_eq
    unfold osc damp
    ring
  have hn := norm_summable hu huv
  change Summable (fun z => ‖I z‖) at hn
  have h := (hn.mul_left u).tsum_le_tsum hm ((osc_summable up).mul_left 4.1)
  rw [tsum_mul_left,tsum_mul_left] at h
  rw [spectral_series_swap hu huv]
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) up).trans h

theorem infinite_tail_weights {u : ℝ} (hu : 99≤u) :
    u*|logEnd u/u-E₂Λ (exp u)| ≤ 4.1*(∑' z, osc u z)+8.4*exp (-u) := by
  have hlog : log 2 ≤ u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (tendsto_const_nhds (x:=u)).mul (log_abel_limit hlog).abs
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop u] with v hv
  exact finite_signed_tail_of_bound hu hv (spectral_norm_weights hu hv)

/-- Nonuniform one-sided signed Abel bound, with the exact per-zero weights.
For an independent summable majorant, bound the two sums term by term. -/
theorem signed_abel_lower_weights {u : ℝ} (hu : 99≤u) :
    logRate u+3*logQ u -
      ((4*exp (-u)+∑' z, damp u z)/u + (4.1*(∑' z, osc u z)+8.4*exp (-u))) ≤
      u*E₂Λ (exp u) := by
  have up : 0<u := by linarith
  apply signed_abel_lower_of_bounds hu _ (infinite_tail_weights hu)
  rw [abs_div,abs_of_pos up]
  exact div_le_div_of_nonneg_right (abs_logQ_weights hu) up.le

end MertensBox

end

section

namespace MertensE064
open Real MertensBox

noncomputable def modeWeight (u : ℝ) (z : CriticalZero) : ℝ :=
  damp u z * (|z.val.im|+1) * boxFactor |z.val.im|

theorem modeWeight_nonneg (u : ℝ) (z : CriticalZero) : 0 ≤ modeWeight u z := by
  unfold modeWeight
  exact mul_nonneg (mul_nonneg (damp_nonneg _ _) (by positivity)) (boxFactor_nonneg _)

/-- Pay the differentiated term, the local remainder and the oscillatory
integral from the same per-zero profile, with one shared spectral budget. -/
theorem joint_spectrum {U : ℝ} (hU : 1499 ≤ U) :
    Summable (modeWeight U) ∧
    (∑' z,modeWeight U z)+(∑' z,damp U z)/1499+4.1*(∑' z,osc U z) ≤ 1.218e-6 := by
  let f := fun z => modeWeight U z+(1/1499)*damp U z+4.1*osc U z
  have h0 : 0 ≤ U := by linarith only [hU]
  have hf (z : CriticalZero) : 0 ≤ f z := by
    dsimp only [f]
    have hd := damp_nonneg U z
    have hm := modeWeight_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    positivity
  have he (z : CriticalZero) : f z ≤ MertensWeightedSecant.ordinateMass z.val *
      exp (U*(z.val.re-1)) * profile |z.val.im| := by
    dsimp only [f,modeWeight,osc,damp,profile]
    rw [mul_comm U (z.val.re-1)]
    change _ ≤ mass z*exp ((z.val.re-1)*U)*_
    exact le_of_eq (by ring)
  obtain ⟨hs,hcap⟩ := series_majorant newRegion hU f hf he
  have hm := hs.of_nonneg_of_le (modeWeight_nonneg U) (fun z => by
    change modeWeight U z ≤ modeWeight U z+(1/1499)*damp U z+4.1*osc U z
    have hd := damp_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    linarith only [hd,ho])
  refine ⟨hm,?_⟩
  have hd := (damp_summable h0).mul_left (1/1499)
  have ho := (osc_summable h0).mul_left 4.1
  dsimp only [f] at hcap
  rw [(hm.add hd).tsum_add ho,hm.tsum_add hd,tsum_mul_left,tsum_mul_left] at hcap
  linarith only [hcap]

end MertensE064
end

section

namespace MertensBox
open Real MeasureTheory Set

theorem boxes_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (f : ℝ → E) (k : ℕ) : boxes h (box h f) k = boxes h f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => change box h (boxes h (box h f) k) = box h (boxes h f (k+1)); rw [ih]

/-- The cost of differentiating the unknown remainder is paid only at the
two endpoints of the first box. No derivative estimate on the remainder
enters the result. -/
theorem boxes_smoothing_compare {h : ℝ} (hh : 0 < h) (k : ℕ) (u C : ℝ)
    (f df : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (df t) t) (hdf : Continuous df)
    (hsmall : ∀ t ∈ Icc (u-((k:ℝ)+1)*h) (u+((k:ℝ)+1)*h), |logQ t+f t| ≤ C) :
    |boxes h (fun t => logRate t+3*logQ t) (k+1) u +
     boxes h (fun t => df t+3*f t) (k+1) u| ≤ (1/h+3)*C := by
  let p := fun t => logQ t+f t
  let d := fun t => logRate t+df t
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hpc : Continuous p := logQ_continuous.add hfc
  have hd (s t : ℝ) : IntervalIntegrable d volume s t :=
    (logRate_integrable s t).add (hdf.intervalIntegrable s t)
  have hfirst (v : ℝ) :
      box h (fun t => d t+3*p t) v = (p (v+h)-p (v-h))/(2*h)+3*box h p v := by
    have hv : v-h ≤ v+h := by linarith
    have hfI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=v-h) (b:=v+h)
      (fun t _ => hf t) (hdf.intervalIntegrable _ _)
    unfold box
    simp only [smul_eq_mul]
    rw [intervalIntegral.integral_add (hd ..) ((hpc.intervalIntegrable ..).const_mul 3),
      intervalIntegral.integral_const_mul]
    unfold d
    rw [intervalIntegral.integral_add (logRate_integrable ..) (hdf.intervalIntegrable ..),
      logRate_integral hv, hfI]
    unfold p
    ring
  have hbound : ‖boxes h (box h (fun t => d t+3*p t)) k u‖ ≤ (1/h+3)*C := by
    apply boxes_bound hh
    intro v hv
    have hs (s : ℝ) (hs : s ∈ Icc (v-h) (v+h)) : |p s| ≤ C := by
      apply hsmall
      constructor <;> linarith only [hv.1,hv.2,hs.1,hs.2]
    have hm := hs (v-h) ⟨le_rfl, by linarith⟩
    have hp := hs (v+h) ⟨by linarith, le_rfl⟩
    have hb := box_bound hh p (u:=v) (C:=C) (fun s h => by simpa [Real.norm_eq_abs] using hs s h)
    rw [Real.norm_eq_abs] at hb ⊢
    rw [hfirst]
    calc _ ≤ |(p (v+h)-p (v-h))/(2*h)|+|3*box h p v| := abs_add_le ..
         _ ≤ (C+C)/(2*h)+3*C := by
           rw [abs_div,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hh),abs_mul,
             abs_of_pos (by norm_num : (0:ℝ)<3)]
           exact add_le_add (div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add hp hm)) (by positivity))
             (mul_le_mul_of_nonneg_left hb (by norm_num))
         _ = _ := by ring
  rw [boxes_first,Real.norm_eq_abs] at hbound
  have he : (fun t => d t+3*p t) =
      (fun t => (logRate t+3*logQ t)+(df t+3*f t)) := by funext t; dsimp only [d,p]; ring
  rw [he,boxes_add] at hbound
  · exact hbound
  · exact fun s t => (logRate_integrable s t).add ((logQ_continuous.intervalIntegrable s t).const_mul 3)
  · exact fun s t => (hdf.add (continuous_const.mul hfc)).intervalIntegrable s t

end MertensBox

end

section

namespace MertensBox
open Real MeasureTheory Set

noncomputable def averagedMode (h : ℝ) (k : ℕ) (u : ℝ) (z : CriticalZero) : ℂ :=
  ((z.val+2)*amp z) * multiplier h (z.val-1)^k * Complex.exp ((z.val-1)*(u:ℂ))

/-- A finite spectral approximant may be differentiated exactly. Its
uniform value error controls the averaged derivative with one boundary
difference, independently of how high the truncation is. -/
theorem finite_spectral_comparison {h : ℝ} (hh : 0 < h) (k : ℕ) (u C : ℝ)
    (F : Finset CriticalZero)
    (he : ∀ v ∈ Icc (u-((k:ℝ)+1)*h) (u+((k:ℝ)+1)*h),
      |logQ v + ∑ z ∈ F, (spectralTerm v z).re| ≤ C) :
    |boxes h (fun v => logRate v+3*logQ v) (k+1) u +
      ∑ z ∈ F, (averagedMode h (k+1) u z).re| ≤ (1/h+3)*C := by
  classical
  let f := fun t : ℝ => ∑ z ∈ F, (spectralTerm t z).re
  let df := fun t : ℝ => ∑ z ∈ F, ((z.val-1)*spectralTerm t z).re
  let modal := fun (z : CriticalZero) (t : ℝ) =>
    (((z.val+2)*amp z)*Complex.exp ((z.val-1)*(t:ℂ))).re
  have hf (v : ℝ) : HasDerivAt f (df v) v :=
    HasDerivAt.fun_sum (fun z _ => spectral_real_derivative z v)
  have hct (z : CriticalZero) : Continuous (fun t => spectralTerm t z) := by
    simp_rw [spectralTerm_eq]; fun_prop
  have hd : Continuous df := continuous_finsetSum _ (fun z _ => Complex.continuous_re.comp
    (continuous_const.mul (hct z)))
  have hm := boxes_smoothing_compare hh k u C f df hf hd he
  have heq : (fun t => df t+3*f t) = (fun t => ∑ z∈F,modal z t) := by
    funext t
    dsimp only [df,f]
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    calc _ = ((z.val-1)*spectralTerm t z + 3*spectralTerm t z).re := by
              simp [Complex.add_re,Complex.mul_re]
         _ = _ := by dsimp only [modal]; congr 1; rw [spectralTerm_eq]; ring
  have each (z : CriticalZero) : boxes h (modal z) (k+1) u = (averagedMode h (k+1) u z).re := by
    have hz : z.val-1 ≠ 0 := by
      intro h
      have hp := z.property.2.1
      rw [sub_eq_zero.mp h] at hp
      simpa using hp
    exact real_mode_boxes hh (z.val-1) ((z.val+2)*amp z) hz (k+1) u
  rw [heq,boxes_sum_real hh F modal (fun z => by dsimp [modal]; fun_prop)] at hm
  simpa only [each] using hm

end MertensBox
end

section

namespace MertensBox
open Real MeasureTheory Filter Set Topology

/-- On the whole positive half-line, the only error in replacing the
infinite spectrum by a finite set is its omitted reciprocal-square mass. -/
theorem finite_value_error {t : ℝ} (ht : log 2 ≤ t) (F : Finset CriticalZero) :
    |logQ t+∑ z∈F,(spectralTerm t z).re| ≤
      4*exp (-t) + ((∑' z, mass z) - ∑ z∈F,mass z) := by
  classical
  have htp : 0 ≤ t := (log_nonneg (by norm_num : (1:ℝ)≤2)).trans ht
  obtain ⟨hs,hfull⟩ := normalized_spectrum ht
  have hnorm : Summable (fun z => ‖spectralTerm t z‖) :=
    mass_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_mass htp)
  let C := ↥((F : Set CriticalZero)ᶜ)
  have tail : ‖∑' z : C, spectralTerm t z.val‖ ≤ ∑' z : C,mass z.val := by
    have hn := hnorm.subtype (fun z => z∈(F:Set CriticalZero)ᶜ)
    have hm := mass_summable.subtype (fun z => z∈(F:Set CriticalZero)ᶜ)
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun z => norm_term_mass htp z.val) hm)
  have hz := hs.sum_add_tsum_compl (s:=F)
  have hm := mass_summable.sum_add_tsum_compl (s:=F)
  have he : (logQ t:ℂ)+(∑ z∈F,spectralTerm t z) =
      ((logQ t:ℂ)+∑' z,spectralTerm t z) - ∑' z : C,spectralTerm t z.val := by
    rw [←hz]; abel
  have hb := (Complex.abs_re_le_norm ((logQ t:ℂ)+∑ z∈F,spectralTerm t z)).trans
    (he ▸ (norm_sub_le ((logQ t:ℂ)+∑' z,spectralTerm t z)
       (∑' z : C,spectralTerm t z.val)).trans (add_le_add hfull tail))
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_sum] at hb
  change (∑ z∈F,mass z) + (∑' z : C,mass z.val) = ∑' z,mass z at hm
  linarith only [hm,hb]

/-- Dominating every finite transformed spectral sum controls the actual
averaged logarithmic derivative. In particular there is no hypothesis
about interchanging the unaveraged derivative with an infinite sum. -/
theorem averaged_principal {h : ℝ} (hh : 0<h) (k : ℕ) (u B : ℝ)
    (hu : log 2 ≤ u-((k:ℝ)+1)*h)
    (bound : ∀ F : Finset CriticalZero, |∑ z∈F, (averagedMode h (k+1) u z).re| ≤ B) :
    |boxes h (fun v => logRate v+3*logQ v) (k+1) u| ≤
      B+(1/h+3)*(4*exp (-(u-((k:ℝ)+1)*h))) := by
  classical
  let lo := u-((k:ℝ)+1)*h
  let R := 4*exp (-lo)
  let X := boxes h (fun v => logRate v+3*logQ v) (k+1) u
  have hsum : Tendsto (fun F : Finset CriticalZero => ∑ z∈F, mass z)
      atTop (𝓝 (∑' z,mass z)) := mass_summable.hasSum
  have hl : Tendsto (fun F : Finset CriticalZero =>
      B+(1/h+3)*(R+((∑' z,mass z)-∑ z∈F,mass z))) atTop (𝓝 (B+(1/h+3)*R)) := by
    simpa only [sub_self,add_zero] using
      (tendsto_const_nhds (x:=B)).add ((tendsto_const_nhds (x:=1/h+3)).mul
        ((tendsto_const_nhds (x:=R)).add ((tendsto_const_nhds (x:=∑' z,mass z)).sub hsum)))
  apply ge_of_tendsto hl (Eventually.of_forall ?_)
  intro F
  let S := ∑ z∈F,(averagedMode h (k+1) u z).re
  have herr := finite_spectral_comparison hh k u (R+((∑' z,mass z)-∑ z∈F,mass z)) F (by
    intro t ht
    have hb := finite_value_error (hu.trans ht.1) F
    apply hb.trans
    apply add_le_add_left
    dsimp [R,lo]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.1)) (by norm_num))
  change |X+S| ≤ _ at herr
  calc |X| = |(X+S)-S| := by rw [add_sub_cancel_right]
       _ ≤ |X+S|+|S| := abs_sub ..
       _ ≤ _ := by linarith only [herr,bound F]

end MertensBox

end

section

namespace MertensBox
open Finset Real MertensCountedBand

private noncomputable def reciprocal (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|

private noncomputable def dyadicBudget (j : ℕ) : ℝ :=
  0.55*((j:ℝ)+1) + 20/(2:ℝ)^j

private theorem dyadic_bound (j : ℕ) (hj : 2 ≤ j) (A : Finset ℂ)
    (hA : ∀ z∈A, 0 < z.re ∧ z.re < 1 ∧ (2:ℝ)^j < |z.im| ∧
      |z.im| ≤ (2:ℝ)^(j+1) ∧ riemannZeta z = 0) :
    (∑ z∈A, reciprocal z) ≤ dyadicBudget j := by
  let g : ℝ := 2^j
  let G : ℝ := 2^(j+1)
  let l := (j:ℝ)+1
  have h4 : 4 ≤ g := by
    calc (4:ℝ) = 2^2 := by norm_num
         _ ≤ g := pow_le_pow_right₀ (by norm_num) hj
  have hp : 0 < g := by linarith
  have hG : G = 2*g := by dsimp [g,G]; rw [pow_succ]; ring
  have hab : g ≤ G := by linarith
  have hL : log G ≤ l := by
    dsimp [G,l]
    rw [log_pow]; push_cast
    have h := mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9] : log 2 ≤ 1)
      (show 0≤(j:ℝ)+1 by positivity)
    linarith only [h]
  have hc := two_sign_count (by linarith : 3≤g) hab A hA
  have hd := rational_count_cap hp hab hL
  have hnum := (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mp hd
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hm : max 0 (l-1.8) ≤ l := max_le hl (by linarith)
  have hm' := mul_le_mul_of_nonneg_left hm hp.le
  have hpos := mul_nonneg hp.le hl
  rw [hG] at hnum hc
  have hcount : (∑ z∈A, (analyticOrderNatAt riemannZeta z:ℝ)) ≤ 0.55*l*g+20 := by
    apply (hc.trans hnum).trans
    rw [show 2*g-g=g by ring]
    have he := div_le_div_of_nonneg_right hm' (by norm_num : 0 ≤ (3.14:ℝ))
    have hfrac : g*l/3.14 ≤ 0.32*(g*l) := by
      calc
        _ = (1/(3.14:ℝ))*(g*l) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hpos
    have hadd : 0.8*l ≤ 0.2*(g*l) := by
      calc
        _ = 0.2*(4*l) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hl) (by norm_num)
    calc
      _ ≤ g*l/3.14+0.8*l+20 := by gcongr
      _ ≤ 0.32*(g*l)+0.2*(g*l)+20 := by gcongr
      _ = 0.52*(g*l)+20 := by ring
      _ ≤ 0.55*(g*l)+20 := by gcongr <;> norm_num
      _ = _ := by ring
  calc
    _ ≤ ∑ z∈A, (analyticOrderNatAt riemannZeta z:ℝ)/g := by
      apply sum_le_sum
      intro z hz
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (hA z hz).2.2.1.le
    _ = (∑ z∈A, (analyticOrderNatAt riemannZeta z:ℝ))/g := by rw [sum_div]
    _ ≤ (0.55*l*g+20)/g := div_le_div_of_nonneg_right hcount hp.le
    _ = dyadicBudget j := by
      change (0.55*l*g+20)/g = 0.55*l+20/g
      field_simp

private theorem total_budget : (∑ j∈Ico 2 23, dyadicBudget j) ≤ 170 := by
  rw [Finset.sum_Ico_eq_sub _ (by decide)]
  norm_num [dyadicBudget,Finset.sum_range_succ]

/-- The bound includes positive and negative ordinates and their analytic
multiplicities, for any low finite set, including sets lacking symmetry. -/
theorem first_reciprocal_finite (Z : Finset ℂ)
    (hZ : ∀ z∈Z, 0<z.re ∧ z.re<1 ∧ riemannZeta z = 0 ∧ |z.im| ≤ boxHeight) :
    (∑ z∈Z, (analyticOrderNatAt riemannZeta z:ℝ)/|z.im|) ≤ 170 := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ (2:ℝ)^j)
  let S := fun j : ℕ => ∑ z∈P j, reciprocal z
  have h0 : P 2 = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro z hz
    obtain ⟨h₀,h₁,hζ,_⟩ := hZ z hz
    have h := ordinate_gt_six (⟨z,h₀,h₁,hζ⟩ : CriticalZero)
    norm_num
    linarith only [h]
  have htop : P 23 = Z := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    exact (hZ z hz).2.2.2.trans (by norm_num [boxHeight])
  have hstep (j : ℕ) (hj : j ∈ Ico 2 23) : S (j+1)-S j ≤ dyadicBudget j := by
    have incl : P j ⊆ P (j+1) := by
      intro z hz
      obtain ⟨hzZ,hlo⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,hlo.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    let A := P (j+1) \ P j
    have ha (z : ℂ) (hz : z∈A) : 0<z.re ∧ z.re<1 ∧ (2:ℝ)^j < |z.im| ∧
        |z.im| ≤ (2:ℝ)^(j+1) ∧ riemannZeta z = 0 := by
      obtain ⟨hb,hnot⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzZ,hhi⟩ := Finset.mem_filter.mp hb
      obtain ⟨h₀,h₁,hζ,_⟩ := hZ z hzZ
      exact ⟨h₀,h₁,lt_of_not_ge (fun e => hnot (Finset.mem_filter.mpr ⟨hzZ,e⟩)),hhi,hζ⟩
    have h := dyadic_bound j (Finset.mem_Ico.mp hj).1 A ha
    have hi := Finset.sum_sdiff (f:=reciprocal) incl
    change (∑ z∈A, reciprocal z)+(∑ z∈P j, reciprocal z) = ∑ z∈P (j+1), reciprocal z at hi
    dsimp only [S]; linarith only [h,hi]
  have htel : ∑ j∈Ico 2 23, (S (j+1)-S j) = S 23-S 2 := by
    rw [sum_Ico_eq_sub _ (by decide),sum_range_sub,sum_range_sub]; ring
  have h := (Finset.sum_le_sum hstep).trans total_budget
  rw [htel] at h
  simpa only [S,h0,htop,sum_empty,sub_zero,reciprocal] using h

noncomputable def lowReciprocal (z : CriticalZero) : ℝ :=
  if |z.val.im| ≤ boxHeight then (analyticOrderNatAt riemannZeta z.val:ℝ)/|z.val.im| else 0

theorem lowReciprocal_nonneg (z : CriticalZero) : 0 ≤ lowReciprocal z := by
  unfold lowReciprocal; split <;> positivity

theorem lowReciprocal_finite (F : Finset CriticalZero) :
    (∑ z∈F, lowReciprocal z) ≤ 170 := by
  classical
  let A := F.filter (fun z => |z.val.im| ≤ boxHeight)
  let Z := A.image Subtype.val
  have hz (z : ℂ) (hz : z∈Z) : 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 ∧ |z.im| ≤ boxHeight := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a.property.1,a.property.2.1,a.property.2.2,(Finset.mem_filter.mp ha).2⟩
  have h := first_reciprocal_finite Z hz
  unfold Z at h
  rw [Finset.sum_image (g:=Subtype.val) (fun a _ b _ e => Subtype.ext e)] at h
  simpa only [A,Finset.sum_filter,lowReciprocal] using h

theorem lowReciprocal_summable : Summable lowReciprocal :=
  summable_of_sum_le lowReciprocal_nonneg lowReciprocal_finite

theorem lowReciprocal_total : ∑' z : CriticalZero, lowReciprocal z ≤ 170 :=
  Real.tsum_le_of_sum_le lowReciprocal_nonneg lowReciprocal_finite

end MertensBox

end

section
section

namespace MertensBox
open Real

abbrev H : ℝ := 5000000
noncomputable abbrev a : ℝ := 4.5e-7
noncomputable abbrev ε : ℝ := 24*a
noncomputable abbrev tailMassBudget : ℝ := 42/H

private theorem exp_lower (n : ℕ) : (2.71:ℝ)^n ≤ exp n := by
  rw [←exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _

theorem low_decay {u : ℝ} (hu : 100-ε ≤ u) : exp (-u/5) ≤ 3e-9 := by
  have hi : (1:ℝ)/3e-9 ≤ exp (19+0.99) := by
    rw [exp_add]
    calc _ ≤ (2.71:ℝ)^19*1.99 := by norm_num
         _ ≤ _ := mul_le_mul (exp_lower 19) (by linarith [add_one_le_exp (0.99:ℝ)]) (by norm_num) (exp_pos _).le
  calc _ ≤ exp (-(19+0.99)) := exp_le_exp.mpr (by dsimp [ε,a] at hu; linarith)
       _ ≤ _ := by rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]; simpa only [one_div] using hi

theorem residual_bound : 4*exp (-99)*(1/a+3+1/99+2.1) ≤ (1e-25 : ℝ) := by
  have hi : (1:ℝ)/1e-35 ≤ exp 99 :=
    (by norm_num : (1:ℝ)/1e-35 ≤ 2.71^99).trans (exp_lower 99)
  have hh : exp (-99) ≤ 1e-35 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]; simpa only [one_div] using hi
  calc _ ≤ 4*(1e-35:ℝ)*(1/a+3+1/99+2.1) := by gcongr
       _ ≤ _ := by norm_num [a]

theorem finite_tail_coefficient : 2*(log H+5)/H ≤ tailMassBudget := by
  have h16 : log H ≤ 16 := by
    apply (log_le_iff_le_exp (by norm_num : 0 < H)).2
    exact (by norm_num : H ≤ (2.71:ℝ)^16).trans (exp_lower 16)
  unfold tailMassBudget
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

private theorem cosh_a : Real.cosh a ≤ 1.01 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=a) (by norm_num [a]))).2
  have h' : exp (-a) ≤ 1 := by
    calc _ ≤ exp 0 := exp_le_exp.mpr (by norm_num [a])
         _ = 1 := exp_zero
  rw [Real.cosh_eq]
  dsimp [a] at h h' ⊢
  linarith

/-- Complex frequencies above H are damped by each of the 24 boxes. -/
theorem high_factor {ρ : ℂ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) (hH : H ≤ |ρ.im|) :
    ‖(Complex.sinh ((a:ℂ)*(ρ-1)) / ((a:ℂ)*(ρ-1)))^24‖ ≤
      (0.45:ℝ)^24*(H/|ρ.im|)^24 := by
  let z := (a:ℂ)*(ρ-1)
  have hp : 0 < |ρ.im| := (by norm_num : 0 < H).trans_le hH
  have hzRe : |z.re| ≤ |a| := by
    dsimp only [z]
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re,abs_mul]
    have hh : |ρ.re-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_one _)
  have hn : ‖Complex.sinh z‖ ≤ 1.01 := by
    calc _ = ‖Complex.exp z-Complex.exp (-z)‖/2 := by rw [Complex.sinh,norm_div]; norm_num
         _ ≤ (‖Complex.exp z‖+‖Complex.exp (-z)‖)/2 := by gcongr; exact norm_sub_le ..
         _ = Real.cosh z.re := by rw [Real.cosh_eq,Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
         _ ≤ 1.01 := (Real.cosh_le_cosh.mpr hzRe).trans cosh_a
  have hd : a*|ρ.im| ≤ ‖z‖ := by
    dsimp only [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num [a] : 0 ≤ a)]
    exact mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (ρ-1)) (by norm_num [a])
  have hq : ‖Complex.sinh z/z‖ ≤ 0.45*(H/|ρ.im|) := by
    rw [norm_div]
    calc _ ≤ 1.01/(a*|ρ.im|) := div_le_div₀ (by norm_num) hn (mul_pos (by norm_num [a]) hp) hd
         _ ≤ _ := by rw [mul_div_assoc',←div_div]; apply div_le_div_of_nonneg_right _ hp.le; norm_num [a,H]
  rw [norm_pow,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hq _

/-- The high numerator, the two absolute-value terms, the signed integral
tail, transformed remainder and the sieve leakage in one normalized budget. -/
theorem total_smoothing_budget :
    (170+5)*(3e-9:ℝ) + (H+1)*tailMassBudget*0.45^24 +
    (5*3e-9+tailMassBudget)/99 + 4.1*((5/6)*3e-9+tailMassBudget/H) + 1e-25 +
    (1+ε/100)*(3.12507*ε/(2*sqrt 72)+3.83e-8) ≤ 2.87e-6 := by
  have h8 : (8.4:ℝ) ≤ sqrt 72 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr : 3.12507*ε/(2*sqrt 72) ≤ 3.12507*ε/(2*8.4) :=
    div_le_div_of_nonneg_left (by norm_num [ε,a]) (by norm_num)
      (mul_le_mul_of_nonneg_left h8 (by norm_num))
  have hleak := mul_le_mul_of_nonneg_left (add_le_add_left hr (3.83e-8:ℝ))
    (by norm_num [ε,a] : 0 ≤ 1+ε/100)
  dsimp [ε,a,H,tailMassBudget] at hleak ⊢
  linarith only [hleak]

end MertensBox
end
end

section

namespace MertensBox
open Real

theorem coeff_bound (z : CriticalZero) : ‖(z.val+2)*amp z‖ ≤
    (analyticOrderNatAt riemannZeta z.val:ℝ)/|z.val.im| + mass z := by
  have hi : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hz : z.val ≠ 0 := by intro h; rw [h] at hi; simpa using hi
  have hplus : z.val+1 ≠ 0 := by
    intro h
    have e := congrArg Complex.im h
    simp only [Complex.add_im,Complex.one_im,add_zero,Complex.zero_im] at e
    simpa [e] using hi
  have he : (z.val+2)*amp z = (analyticOrderNatAt riemannZeta z.val:ℂ)/z.val+amp z := by
    unfold amp; field_simp [hz,hplus]; ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ (amp_le z))
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hi (Complex.abs_im_le_norm _)

private theorem five_million_term {L : ℝ} (hL : 100 ≤ L) (rectangle : BoxHyp)
    (z : CriticalZero) :
    ‖averagedMode a 24 L z‖ ≤ 3e-9*(lowReciprocal z+mass z) +
      ((H+1)*0.45^24)*highMass z := by
  let w := z.val-1
  have hw : w ≠ 0 := by
    intro h
    have hh := z.property.2.1
    rw [show z.val=1 from sub_eq_zero.mp h] at hh
    simpa using hh
  let coeff := (z.val+2)*amp z
  let osc := multiplier a w^24*Complex.exp (w*(L:ℂ))
  have hnorm : ‖averagedMode a 24 L z‖ = ‖coeff‖*‖osc‖ := by
    dsimp only [averagedMode,coeff,osc,w]
    rw [mul_assoc,norm_mul]
  rw [hnorm]
  by_cases hlow : |z.val.im| ≤ H
  · have ho : ‖osc‖ ≤ 3e-9 := by
      have hp := boxes_bound (h:=a) (by norm_num [a])
        (fun t : ℝ => Complex.exp (w*(t:ℂ))) 24 L (C:=3e-9) (by
          intro t ht
          have hT : 100-ε ≤ t := by
            have h := ht.1
            dsimp [ε,a] at h ⊢; norm_num at h; linarith
          have ht0 : 0 ≤ t := by dsimp [ε,a] at hT; linarith
          have hz := rectangle z hlow
          rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
          change exp ((z.val.re-1)*t) ≤ 3e-9
          exact (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hz ht0] :
            (z.val.re-1)*t ≤ -t/5)).trans (low_decay hT))
      change ‖multiplier a w^24 * Complex.exp (w*(L:ℂ))‖ ≤ 3e-9
      simpa only [boxes_exp (by norm_num [a] : 0<a) hw, multiplier] using hp
    have hc : ‖coeff‖ ≤ lowReciprocal z+mass z := by
      simp only [lowReciprocal, if_pos (show |z.val.im| ≤ boxHeight from hlow)]
      exact coeff_bound z
    have hp := mul_le_mul hc ho (norm_nonneg _) (add_nonneg (lowReciprocal_nonneg z) (mass_nonneg z))
    have hhigh := highMass_nonneg z
    have hb : 0 ≤ ((H+1)*0.45^24)*highMass z := by positivity
    linarith only [hp,hb]
  · have hg : H < |z.val.im| := lt_of_not_ge hlow
    have hpos : 0 < |z.val.im| := (by norm_num : 0 < H).trans hg
    have hm : ‖multiplier a w^24‖ ≤ (0.45:ℝ)^24*(H/|z.val.im|)^24 := by
      simpa only [multiplier,w,mul_comm (z.val-1) (a:ℂ)] using
        high_factor z.property.1.le z.property.2.1.le hg.le
    have he : ‖Complex.exp (w*(L:ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      apply (exp_le_exp.mpr ?_).trans_eq exp_zero
      change (z.val.re-1)*L ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.property.2.1.le) (by linarith)
    have ho : ‖osc‖ ≤ 0.45^24*(H/|z.val.im|)^24 := by
      dsimp only [osc]; rw [norm_mul]
      exact (mul_le_mul hm he (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hr : H/|z.val.im| ≤ 1 := (div_le_one hpos).2 hg.le
    have hrp : 0 ≤ H/|z.val.im| := by positivity
    have hp1 : (H/|z.val.im|)^24 ≤ H/|z.val.im| := by
      simpa using pow_le_pow_of_le_one hrp hr (by decide : 1 ≤ 24)
    have hp0 : (H/|z.val.im|)^24 ≤ 1 := pow_le_one₀ hrp hr
    have hpow : (|z.val.im|+1)*(H/|z.val.im|)^24 ≤ H+1 := by
      have ht := mul_le_mul_of_nonneg_left hp1 (abs_nonneg z.val.im)
      rw [show |z.val.im| * (H/|z.val.im|)=H by field_simp] at ht
      linarith only [ht,hp0]
    have hc : ‖coeff‖ ≤ (|z.val.im|+1)*mass z := by
      apply (coeff_bound z).trans_eq
      unfold mass; field_simp
    have hh : ‖coeff‖*‖osc‖ ≤ ((H+1)*0.45^24)*mass z := by
      calc _ ≤ ((|z.val.im|+1)*mass z)*(0.45^24*(H/|z.val.im|)^24) :=
             mul_le_mul hc ho (norm_nonneg _) (mul_nonneg (by positivity) (mass_nonneg z))
           _ = ((|z.val.im|+1)*(H/|z.val.im|)^24)*(0.45^24*mass z) := by ring
           _ ≤ (H+1)*(0.45^24*mass z) := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by norm_num) (mass_nonneg z))
           _ = _ := by ring
    rw [highMass,if_pos (show boxHeight < |z.val.im| from hg)]
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (add_nonneg (lowReciprocal_nonneg z) (mass_nonneg z))))

theorem five_million_finite {L : ℝ} (hL : 100≤L) (rectangle : BoxHyp) (F : Finset CriticalZero) :
    |∑ z ∈ F,(averagedMode a 24 L z).re| ≤ (170+5)*3e-9+(H+1)*tailMassBudget*0.45^24 := by
  have hlo := lowReciprocal_finite F
  have hm := (mass_summable.sum_le_tsum F (fun z _ => mass_nonneg z)).trans mass_total
  have hh := (highMass_summable.sum_le_tsum F (fun z _ => highMass_nonneg z)).trans highMass_total
  have hcoef : 0 ≤ (H+1)*0.45^24 := by norm_num [H]
  calc _ ≤ ∑ z∈F,|(averagedMode a 24 L z).re| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ z∈F, (3e-9*(lowReciprocal z+mass z)+((H+1)*0.45^24)*highMass z) :=
         Finset.sum_le_sum (fun z _ => (Complex.abs_re_le_norm _).trans (five_million_term hL rectangle z))
       _ ≤ _ := by
         rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib]
         change ∑ z∈F, highMass z ≤ tailMassBudget at hh
         exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hlo hm) (by norm_num))
           (mul_le_mul_of_nonneg_left hh hcoef)).trans_eq (by ring)

/-- Principal contribution for the twenty-four centered boxes. -/
theorem five_million_principal {L : ℝ} (hL : 100 ≤ L) (rectangle : BoxHyp) :
    |boxes a (fun v => logRate v+3*logQ v) 24 L| ≤
      (170+5)*3e-9+(H+1)*tailMassBudget*0.45^24+(1/a+3)*(4*exp (-99)) := by
  have h99 : 99 ≤ L-((23:ℝ)+1)*a := by dsimp [a]; linarith
  have hlog : log 2 ≤ L-((23:ℝ)+1)*a := by linarith only [h99,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hp := averaged_principal (h:=a) (by norm_num [a]) 23 L _ hlog (five_million_finite hL rectangle)
  apply hp.trans (add_le_add_right _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num [a])
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact exp_le_exp.mpr (neg_le_neg h99)

end MertensBox

end

section

namespace MertensE064

open Real MertensBox

private theorem cosh_width : Real.cosh halfWidth ≤ 1.000001 := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=halfWidth) (by norm_num [halfWidth]))).2
  have hm := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -halfWidth)
    (by norm_num [halfWidth]))).2
  rw [Real.cosh_eq]
  dsimp [halfWidth] at he hm ⊢
  linarith only [he,hm]


private theorem multiplier_bound (z : CriticalZero) :
    ‖MertensBox.multiplier halfWidth (z.val-1)‖ ≤ 1.000001/(halfWidth*|z.val.im|) := by
  let w := (z.val-1)*(halfWidth:ℂ)
  have hp : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hr : |w.re| ≤ |halfWidth| := by
    simp only [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,Complex.one_re,abs_mul]
    have hh : |z.val.re-1| ≤ 1 := abs_le.mpr ⟨by linarith only [z.property.1],by linarith only [z.property.2.1]⟩
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (one_mul _)
  have hn : ‖Complex.sinh w‖ ≤ 1.000001 := by
    calc _ = ‖Complex.exp w-Complex.exp (-w)‖/2 := by rw [Complex.sinh,norm_div]; norm_num
         _ ≤ (‖Complex.exp w‖+‖Complex.exp (-w)‖)/2 := by gcongr; exact norm_sub_le ..
         _ = Real.cosh w.re := by rw [Real.cosh_eq,Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
         _ ≤ _ := (Real.cosh_le_cosh.mpr hr).trans cosh_width
  have hd : halfWidth*|z.val.im| ≤ ‖w‖ := by
    change _ ≤ ‖(z.val-1)*(halfWidth:ℂ)‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : 0<halfWidth), mul_comm ‖z.val-1‖ halfWidth]
    exact mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (z.val-1)) (by norm_num)
  change ‖Complex.sinh w / w‖ ≤ _
  rw [norm_div]
  exact div_le_div₀ (by norm_num) hn (mul_pos (by norm_num : 0<halfWidth) hp) hd

/-- Simultaneous support and transform bounds for the physical two-box mode. -/
theorem mode_bound (center : ℝ) (z : CriticalZero) :
    ‖averagedMode halfWidth 2 center z‖ ≤
      mass z * Real.exp ((center-2*halfWidth)*(z.val.re-1)) * (|z.val.im|+1) *
        boxFactor |z.val.im| := by
  let w := z.val-1
  let U := center-2*halfWidth
  let E := Real.exp (U*(z.val.re-1))
  let osc := MertensBox.multiplier halfWidth w ^ 2 * Complex.exp (w*(center:ℂ))
  have hw : w ≠ 0 := by
    intro h; have hh := z.property.2.1; rw [show z.val = 1 from sub_eq_zero.mp h] at hh; simpa using hh
  have he (v : ℝ) (hv : U ≤ v) : ‖Complex.exp (w*(v:ℂ))‖ ≤ E := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply Real.exp_le_exp.mpr
    change (z.val.re-1)*v ≤ U*(z.val.re-1)
    rw [mul_comm (z.val.re-1)]
    exact mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr z.property.2.1.le)
  have hsup : ‖osc‖ ≤ E := by
    change ‖(Complex.sinh (w*(halfWidth:ℂ))/(w*(halfWidth:ℂ)))^2*Complex.exp (w*(center:ℂ))‖ ≤ E
    rw [←boxes_exp (by norm_num : 0<halfWidth) hw 2 center]
    apply boxes_bound (by norm_num : 0<halfWidth)
    intro v hv
    apply he
    simpa only [U,Nat.cast_ofNat] using hv.1
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let G := |z.val.im|
  let numerator := min ((1.000001:ℝ)^2) (4*halfWidth^2+(Real.sin (halfWidth*G))^2)
  have hmul : ‖MertensBox.multiplier halfWidth w‖^2 ≤ numerator/(halfWidth*G)^2 := by
    have hflat := pow_le_pow_left₀ (norm_nonneg _) (multiplier_bound z) 2
    rw [div_pow] at hflat
    have hsine := MertensSineMode.multiplier_sq_le (h:=halfWidth) (by norm_num [halfWidth])
      (by norm_num [halfWidth]) z (le_rfl : |Real.sin (halfWidth*G)| ≤ |Real.sin (halfWidth*G)|)
    rw [sq_abs] at hsine
    dsimp only [numerator]
    rcases le_total ((1.000001:ℝ)^2) (4*halfWidth^2+(Real.sin (halfWidth*G))^2) with h|h
    · rw [min_eq_left h]; exact hflat
    · rw [min_eq_right h]; exact hsine
  have hdamp : ‖osc‖ ≤ E*(numerator/(halfWidth*G)^2) := by
    dsimp only [osc]; rw [norm_mul,norm_pow,mul_comm E]
    have hnum : 0 ≤ numerator := le_min (sq_nonneg _) (by positivity)
    exact mul_le_mul hmul (he center (by dsimp [U]; norm_num [halfWidth]))
      (norm_nonneg _) (div_nonneg hnum (sq_nonneg _))
  have hboth : ‖osc‖ ≤ E*boxFactor G := by
    change ‖osc‖ ≤ E*min 1 (numerator/(halfWidth*G)^2)
    rw [mul_min_of_nonneg _ _ hE,mul_one]
    exact le_min hsup hdamp
  have hγ : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hcoeff : ‖(z.val+2)*amp z‖ ≤ mass z*(|z.val.im|+1) := by
    apply (coeff_bound z).trans_eq
    unfold mass
    field_simp [hγ.ne']
  calc ‖averagedMode halfWidth 2 center z‖ = ‖(z.val+2)*amp z‖ * ‖osc‖ := by
          unfold averagedMode; dsimp only [osc,w]; rw [mul_assoc _ (MertensBox.multiplier _ _ ^ 2), norm_mul]
       _ ≤ (mass z*(|z.val.im|+1))*(E*boxFactor G) :=
          mul_le_mul hcoeff hboth (norm_nonneg _) (mul_nonneg (mass_nonneg _) (by positivity))
       _ = _ := by dsimp only [E,U,G]; ring

end MertensE064
end

section

namespace MertensBox
open Real GoldbachMertensSource

theorem damp_antitone {U v : ℝ} (hUv : U≤v) (z : CriticalZero) : damp v z ≤ damp U z := by
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg z)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hUv (sub_nonpos.mpr z.property.2.1.le))

theorem osc_antitone {U v : ℝ} (hUv : U≤v) (z : CriticalZero) : osc v z ≤ osc U z :=
  div_le_div_of_nonneg_right (damp_antitone hUv z) (abs_nonneg _)

/-- Keep the actual zero masses at the left endpoint, uniformly at every
point of the translated averaging window. -/
theorem signed_abel_lower_triangle_uniform {U v : ℝ} (hU : 1739≤U) (hUv : U≤v) :
    logRate v + 3*logQ v -
      ((∑' z, damp U z)/1739 + 4.1*(∑' z, osc U z) + (4/1739+8.4)*exp (-U)) ≤
      v*E₂Λ (exp v) := by
  have hU0 : 0≤U := by linarith
  have hv0 := hU0.trans hUv
  have hv := hU.trans hUv
  have hd := (damp_summable hv0).tsum_le_tsum (damp_antitone hUv) (damp_summable hU0)
  have ho := (osc_summable hv0).tsum_le_tsum (osc_antitone hUv) (osc_summable hU0)
  have he : exp (-v) ≤ exp (-U) := exp_le_exp.mpr (neg_le_neg hUv)
  have hD0 : 0≤∑' z,damp U z := tsum_nonneg (damp_nonneg U)
  have hs : (4*exp (-v)+∑' z,damp v z)/v ≤ (4*exp (-U)+∑' z,damp U z)/1739 := by
    exact div_le_div₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hd) (by norm_num) hv
  apply le_trans _ (signed_abel_lower_weights (by linarith only [hv] : 99≤v))
  apply sub_le_sub_left
  linarith only [hs,ho,he]

end MertensBox

end

section

namespace MertensBox
open Real GoldbachMertensSource

/-- Keep the actual zero masses at the left endpoint, uniformly at every
point of the translated averaging window. -/
theorem signed_abel_lower_e064_uniform {U v : ℝ} (hU : 1499≤U) (hUv : U≤v) :
    logRate v + 3*logQ v -
      ((∑' z, damp U z)/1499 + 4.1*(∑' z, osc U z) + (4/1499+8.4)*exp (-U)) ≤
      v*E₂Λ (exp v) := by
  have hU0 : 0≤U := by linarith
  have hv0 := hU0.trans hUv
  have hv := hU.trans hUv
  have hd := (damp_summable hv0).tsum_le_tsum (damp_antitone hUv) (damp_summable hU0)
  have ho := (osc_summable hv0).tsum_le_tsum (osc_antitone hUv) (osc_summable hU0)
  have he : exp (-v) ≤ exp (-U) := exp_le_exp.mpr (neg_le_neg hUv)
  have hD0 : 0≤∑' z,damp U z := tsum_nonneg (damp_nonneg U)
  have hs : (4*exp (-v)+∑' z,damp v z)/v ≤ (4*exp (-U)+∑' z,damp U z)/1499 := by
    exact div_le_div₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hd) (by norm_num) hv
  apply le_trans _ (signed_abel_lower_weights (by linarith only [hv] : 99≤v))
  apply sub_le_sub_left
  linarith only [hs,ho,he]

end MertensBox

end

section

namespace MertensPrimeWindow
open Finset Real ExplicitReciprocalTail

noncomputable def primeWindow (a b : ℝ) : ℕ :=
  ((Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card

theorem reciprocal_leak {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    primeSum y ≤ strictSum x + (primeWindow x y : ℝ)/x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊y⌋₊).filter Nat.Prime
  let W := (Icc ⌈x⌉₊ ⌊y⌋₊).filter Nat.Prime
  have hy := hx.trans_le hxy
  have sub : A ⊆ B := by
    intro p hp
    obtain ⟨hr,hp'⟩ := mem_filter.mp hp
    have hpx : (p:ℝ) < x := Nat.lt_ceil.mp (mem_range.mp hr)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,(Nat.le_floor_iff hy.le).mpr (hpx.le.trans hxy)⟩,hp'⟩
  have diff : B \ A ⊆ W := by
    intro p hp
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hp'⟩ := mem_filter.mp hb
    have hpx : ⌈x⌉₊ ≤ p := by
      by_contra! h
      exact ha (mem_filter.mpr ⟨mem_range.mpr h,hp'⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpx,(mem_Ioc.mp hI).2⟩,hp'⟩
  have hs := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) sub
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ (W.card:ℝ)/x := by
    calc _ ≤ ∑ _p ∈ B \ A, (1:ℝ)/x := by
           apply sum_le_sum
           intro p hp
           have hpx : x ≤ (p:ℝ) := Nat.ceil_le.mp (mem_Icc.mp (mem_filter.mp (diff hp)).1).1
           exact div_le_div_of_nonneg_left zero_le_one hx hpx
         _ = ((B \ A).card:ℝ)/x := by simp [div_eq_mul_inv]
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card diff) hx.le
  change (∑ p ∈ B, 1/(p:ℝ)) ≤ (∑ p ∈ A, 1/(p:ℝ)) + (W.card:ℝ)/x
  linarith only [hs,hmax]

def SieveBound : Prop :=
  ∀ a y z : ℝ, 0 < a → 0 < y → 1 < z →
    (primeWindow a (a+y):ℝ) ≤ 2*y/log z + 6*z*(1+log z)^3

private theorem leakage_constant {L : ℝ} (hL : 100 ≤ L) :
    6*L*(1+0.64*L)^3*exp (-(0.36*L)) ≤ 3.83e-8 := by
  have hp : 0 < L := by linarith
  have h1 : 1+0.64*L ≤ 65*(L/100) := by linarith
  have hpoly : 6*L*(1+0.64*L)^3 ≤ (6*100*65^3)*(L/100)^4 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+0.64*L) h1 3) (by linarith : 0 ≤ 6*L)
    nlinarith only [hh]
  have hg : (L/100)^4 ≤ exp (0.36*(L-100)) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ L/100)
      (show L/100 ≤ exp (L/100-1) by linarith only [add_one_le_exp (L/100-1)]) 4
    calc _ ≤ _ := h
         _ = exp (4*(L/100-1)) := by rw [← exp_nat_mul]; norm_num
         _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hn : (6*100*65^3:ℝ)*exp (-36) ≤ 3.83e-8 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.71828:ℝ))
      (show (2.71828:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 36
    rw [← exp_nat_mul] at hh
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    norm_num at hh
    linarith only [hh]
  calc _ ≤ ((6*100*65^3)*(L/100)^4)*exp (-(0.36*L)) :=
           mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
       _ ≤ ((6*100*65^3)*exp (0.36*(L-100)))*exp (-(0.36*L)) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) (exp_pos _).le
       _ = (6*100*65^3)*exp (-36) := by rw [mul_assoc,←exp_add]; congr 2 <;> ring
       _ ≤ _ := hn

theorem normalized_leak_parameters (sieve : SieveBound) {L u α C R : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hu : 0 < u) (hε : u ≤ 1.1e-5)
    (hC : (2/α)*1.000021 ≤ C)
    (hR : 6*L*(1+α*L)^3*exp (-((1-α)*L)) ≤ R) :
    L*(primeSum (exp (L+u)) - strictSum (exp L)) ≤ C*u + R := by
  let x := exp L
  let z := exp (α*L)
  have hx : 0 < x := exp_pos _
  have hpos : 0 < L := hL
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (mul_pos hα hL)
  have hlogz : log z = α*L := log_exp _
  have heu : 1 < exp u := Real.one_lt_exp_iff.mpr hu
  have hxy : exp (L+u) = x + x*(exp u-1) := by rw [exp_add]; dsimp [x]; ring
  have hy : 0 < x*(exp u-1) := mul_pos hx (sub_pos.mpr heu)
  have hc := sieve x (x*(exp u-1)) z hx hy hz
  have h := reciprocal_leak hx (show x ≤ x+x*(exp u-1) by linarith)
  rw [hxy]
  change L*(primeSum (x+x*(exp u-1))-strictSum x) ≤ _
  have hratio : z/x = exp (-((1-α)*L)) := by
    dsimp [z,x]; rw [← exp_sub]; congr 1; ring
  have eh : exp u-1 ≤ 1.000021*u := by
    have hneg := add_one_le_exp (-u)
    rw [exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_right hneg (exp_pos u).le
    rw [inv_mul_cancel₀ (exp_pos u).ne'] at hmul
    have h1 : 0 < 1-u := by linarith
    have hx' : exp u ≤ 1/(1-u) := (le_div_iff₀ h1).mpr (by linarith only [hmul])
    have hh : 1/(1-u) ≤ 1 + 1.000021*u := by
      apply (div_le_iff₀ h1).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hε hu.le,hu.le]
    linarith only [hx',hh]
  have hineq := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hx.le) hpos.le
  have ht : L*((2*(x*(exp u-1))/log z+6*z*(1+log z)^3)/x) =
      (2/α)*(exp u-1) + 6*L*(1+α*L)^3*exp (-((1-α)*L)) := by
    rw [← hratio,hlogz]
    field_simp [hα.ne',hL.ne',hx.ne']
    <;> ring
  rw [ht] at hineq
  calc _ ≤ L*((primeWindow x (x+x*(exp u-1)):ℝ)/x) :=
           mul_le_mul_of_nonneg_left (by linarith only [h]) hpos.le
       _ ≤ _ := hineq
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left eh (by positivity : 0≤2/α), mul_le_mul_of_nonneg_right hC hu.le,hR]

theorem normalized_leak (sieve : SieveBound) {L u : ℝ} (hL : 100 ≤ L)
    (hu : 0 < u) (hε : u ≤ 1.1e-5) :
    L*(primeSum (exp (L+u)) - strictSum (exp L)) ≤ 3.12507*u + 3.83e-8 :=
  normalized_leak_parameters (α:=0.64) sieve (by linarith only [hL]) (by norm_num) hu hε (by norm_num)
    (by convert leakage_constant hL using 1 <;> norm_num)

end MertensPrimeWindow
end

section

namespace SmoothedMertensTransfer
open Real Finset MeasureTheory ExplicitReciprocalTail
open MertensPrimeWindow

noncomputable abbrev ε : ℝ := 20/1895608

private theorem primeSum_nonneg (t : ℝ) : 0 ≤ primeSum t :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem primeSum_mono {a b : ℝ} (hab : a ≤ b) : primeSum a ≤ primeSum b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc (le_refl 0) (Nat.floor_mono hab)
  · intro p _ _; positivity

theorem inclusive_le_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    primeSum a ≤ strictSum b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpI,hprime⟩ := Finset.mem_filter.mp hp
    have hpa := (Nat.le_floor_iff ha).mp (Finset.mem_Ioc.mp hpI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (hpa.trans_lt hab)),hprime⟩
  · intro p _ _; positivity

private theorem endpoint_mass {L : ℝ} (hL : 100 ≤ L) : L/exp L ≤ 3.83e-8 := by
  have hlarge : (2e8:ℝ) ≤ exp 20 := by
    calc (2e8:ℝ) ≤ (2.7:ℝ)^20 := by norm_num
         _ ≤ exp 1^20 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
         _ = exp 20 := by rw [←exp_nat_mul]; norm_num
  have hlin : L ≤ 2*exp (L-20) := by linarith only [hL,add_one_le_exp (L-20)]
  apply (div_le_iff₀ (exp_pos _)).2
  calc L ≤ 2*exp (L-20) := hlin
       _ ≤ (3.83e-8*exp 20)*exp (L-20) := by gcongr; linarith only [hlarge]
       _ = _ := by rw [mul_assoc, ←exp_add,show 20+(L-20)=L by ring]

theorem leak_small_window (sieve : SieveBound) {L y : ℝ} (hL : 100 ≤ L) (hy : y ≤ L+1.1e-5) :
    L*(primeSum (exp y)-strictSum (exp L)) ≤ 3.12507*max (y-L) 0+3.83e-8 := by
  have hLp : 0 ≤ L := by linarith
  rcases lt_trichotomy y L with hl | he | hg
  · have h := mul_nonpos_of_nonneg_of_nonpos hLp
      (sub_nonpos.mpr (inclusive_le_strict (exp_pos y).le (exp_lt_exp.mpr hl)))
    exact h.trans (by positivity)
  · subst y
    have h := (strict_endpoints (exp L) (exp_pos L)).2
    have hh := mul_le_mul_of_nonneg_left h hLp
    have hi := endpoint_mass hL
    rw [sub_self,max_self,mul_zero,zero_add]
    rw [div_eq_mul_inv] at hi
    simp only [one_div] at hh
    linarith only [hh,hi]
  · have hu : y-L ≤ 1.1e-5 := by linarith only [hy]
    have h := MertensPrimeWindow.normalized_leak sieve hL (sub_pos.mpr hg) hu
    rw [show L+(y-L)=y by ring] at h
    rw [max_eq_left (sub_nonneg.mpr hg.le)]
    exact h

private theorem leak (sieve : SieveBound) {L y : ℝ} (hL : 100 ≤ L) (hy : y ≤ L+ε) :
    L*(primeSum (exp y)-strictSum (exp L)) ≤ 3.12507*max (y-L) 0+3.83e-8 :=
  leak_small_window sieve hL (by dsimp [ε] at hy; linarith only [hy])

private theorem log_loss {L y : ℝ} (hL : 100 ≤ L) (hl : L-2*ε ≤ y) (hu : y ≤ L+ε) :
    L*(log L-log y) ≤ L-y+1e-11 := by
  have h0 : 0 < L := by linarith
  have hy : 99 ≤ y := by dsimp [ε] at hl; linarith
  have hyp : 0 < y := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos h0 hyp)
  rw [log_div h0.ne' hyp.ne'] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog h0.le
  have heq : L*(L/y-1) = L-y+(L-y)^2/y := by field_simp; ring
  rw [heq] at hh
  have hsq : (L-y)^2 ≤ (2*ε)^2 := by
    nlinarith only [mul_nonneg (by linarith only [hl] : 0 ≤ 2*ε-(L-y))
      (by dsimp [ε] at hu ⊢; linarith only [hu] : 0 ≤ 2*ε+(L-y))]
  have hrem : (L-y)^2/y ≤ 1e-11 := by
    apply (div_le_iff₀ hyp).2
    dsimp only [ε] at hsq
    linarith only [hsq,hy]
  linarith only [hh,hrem]

private theorem primeSum_exp_measurable : Measurable (fun y : ℝ => primeSum (exp y)) := by
  let f := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1:ℝ)/p
  exact ((measurable_of_countable f).comp Nat.measurable_floor).comp measurable_exp

/-- The signed smoothed error, two moment inequalities, and a one-sided
prime-count bound imply the lower bound on the original strict sum. -/
theorem strict_lower_at_log (sieve : SieveBound) {L : ℝ} (hL : 100 ≤ L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, L-2*ε ≤ y ∧ y ≤ L+ε)
    (hmean : L-0.105*ε ≤ ∫ y, y ∂μ)
    (hpositive : (∫ y, max (y-L) 0 ∂μ) ≤ 0.046*ε)
    (hsmooth : -0.245e-6 ≤ L*(∫ y, primeSum (exp y)-log y-mertensConstant ∂μ)) :
    log L + mertensConstant-2964e-9/L ≤ strictSum (exp L) := by
  let f := fun y : ℝ => primeSum (exp y)-log y-mertensConstant
  let C := L*(strictSum (exp L)-log L-mertensConstant)+3.83e-8+1e-11+L
  let excess := fun y : ℝ => max (y-L) 0
  have hLp : 0 < L := by linarith
  have hs {y : ℝ} (hy : L-2*ε ≤ y) : 1 ≤ y := by dsimp only [ε] at hy; linarith
  have hyI : Integrable (fun y : ℝ => y) μ := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (L+ε)
    filter_upwards [hsupp] with y hy
    change ‖y‖ ≤ L+ε
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hs hy.1))]
    exact hy.2
  have hposI : Integrable excess μ := by
    apply Integrable.of_bound ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable ε
    filter_upwards [hsupp] with y hy
    change ‖max (y-L) 0‖ ≤ ε
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hy.2]) (by norm_num [ε])
  have hfI : Integrable f μ := by
    apply Integrable.of_bound ((primeSum_exp_measurable.sub measurable_log).sub measurable_const).aestronglyMeasurable
      (primeSum (exp (L+ε)) + log (L+ε) + |mertensConstant|)
    filter_upwards [hsupp] with y hy
    have hy1 := hs hy.1
    have hylog := log_nonneg hy1
    have htop := log_le_log (zero_lt_one.trans_le hy1) hy.2
    have hP := primeSum_mono (exp_le_exp.mpr hy.2)
    change ‖primeSum (exp y)-log y-mertensConstant‖ ≤ _
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have hN := primeSum_nonneg (exp y)
    constructor <;> linarith only [hylog,htop,hP,hN,le_abs_self mertensConstant,neg_le_abs mertensConstant]
  have hAE : ∀ᵐ y ∂μ, L*f y ≤ (C-y)+3.12507*excess y := by
    filter_upwards [hsupp] with y hy
    dsimp only [f,C,excess]
    linarith only [leak sieve hL hy.2,log_loss hL hy.1 hy.2]
  have hi := integral_mono_ae (hfI.const_mul L)
    (((integrable_const C).sub hyI).add (hposI.const_mul (3.12507:ℝ))) hAE
  have hA : Integrable (fun y : ℝ => C-y) μ := (integrable_const C).sub hyI
  have hB : Integrable (fun y : ℝ => (3.12507:ℝ)*excess y) μ := hposI.const_mul _
  change (∫ y,L*f y ∂μ) ≤ (∫ y,(C-y)+3.12507*excess y ∂μ) at hi
  rw [integral_const_mul, integral_add hA hB,
    integral_sub (f:=fun _ : ℝ => C) (g:=fun y : ℝ => y) (integrable_const C) hyI,
    integral_const_mul,integral_const] at hi
  simp only [probReal_univ,one_smul] at hi
  dsimp only [C,f,excess] at hi
  have h := mul_le_mul_of_nonneg_left hpositive (by norm_num : (0:ℝ) ≤ 3.12507)
  have hb : 0.105*ε + 3.12507*(0.046*ε) + 3.83e-8 + 1e-11 + 0.245e-6
      ≤ (2964e-9:ℝ) := by norm_num [ε]
  apply le_of_mul_le_mul_left (a:=L) _ hLp
  have hcan : L*(2964e-9/L) = (2964e-9:ℝ) := by field_simp
  linarith only [hsmooth,hi,h,hmean,hb,hcan]

/-- The original bound at x, for a probability measure depending on x. -/
theorem strict_lower (sieve : SieveBound) {x : ℝ} (hx : exp 100 < x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, log x-2*ε ≤ y ∧ y ≤ log x+ε)
    (hmean : log x-0.105*ε ≤ ∫ y, y ∂μ)
    (hpositive : (∫ y, max (y-log x) 0 ∂μ) ≤ 0.046*ε)
    (hsmooth : -0.245e-6 ≤ log x*(∫ y, primeSum (exp y)-log y-mertensConstant ∂μ)) :
    log (log x) + (eulerMascheroniConstant + ∑' p : Nat.Primes,
      (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) - 2964e-9/log x ≤
        ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p := by
  have hL : 100 ≤ log x := by simpa using (log_le_log (exp_pos 100) hx.le)
  have h := strict_lower_at_log sieve hL μ hsupp hmean hpositive hsmooth
  simpa only [strictSum,mertensConstant,exp_log ((exp_pos 100).trans hx)] using h

end SmoothedMertensTransfer

end

section

/-
Copyright (c) 2023 and 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

Adapted from AlexKontorovich/PrimeNumberTheoremAnd at revision
471f10c8164d59ed782680c5cd5d884e632e43c9, the files AuxResults,
Basic, Selberg, SelbergBounds, and BrunTitchmarsh. Local symbols are expanded
and the argument is specialized to the explicit finite-interval theorem.
-/


/- AuxResults -/
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [ite_eq_right hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [ite_eq_right hl, sum_eq_zero]; intro d hd
    rw [ite_eq_right, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, ite_eq_left hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ ite_eq_right fun h => hd_ne.symm h.1
    · exact fun h ↦ ite_eq_right fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [ite_eq_left]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end


/- Basic -/
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - s.nu p))

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors s.prodPrimes) : s.nu d ≠ 0 := by
  apply ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, s.weights d * delta (Nat.gcd s.prodPrimes d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ s.prodPrimes) (hd_ne_one : d ≠ 1) : s.nu d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ s.prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : s.nu l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * (s.nu d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub _ hl.ne_zero]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree s.nu s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose
  exact multiplicative_zero_of_zero_dvd s.nu s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ = ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {n | n ∣ s.prodPrimes} (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (s.nu y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  calc
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors s.prodPrimes, μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        s.nu d1 * w d1 * s.nu d2 * w d2 * (s.nu (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ s.prodPrimes :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors s.prodPrimes) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes, (∑ l ∈ divisors s.prodPrimes,
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ s.prodPrimes := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve
end


/- Selberg -/
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms s.toBoundingSieve) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms s.toBoundingSieve) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, ite_eq_right hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => ite_eq_right ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [ite_eq_left hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms s.toBoundingSieve) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms s.toBoundingSieve) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · exact inv_nonneg.mpr (s.nu_pos_of_dvd_prodPrimes hdP).le
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [ite_eq_right]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[ite_eq_left]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply ite_eq_right; revert hmlk; contrapose; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply ite_eq_right;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [ite_eq_right h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [ite_eq_right]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [ite_eq_left h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms s.toBoundingSieve) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms s.toBoundingSieve) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [ite_eq_right, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms s.toBoundingSieve) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [ite_eq_left (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s.toBoundingSieve) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms s.toBoundingSieve) l * (SelbergSieve.selbergTerms s.toBoundingSieve) l * (SelbergSieve.selbergTerms s.toBoundingSieve) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply ne_of_gt; apply selbergBoundingSum_pos

lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms s.toBoundingSieve) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms s.toBoundingSieve) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms s.toBoundingSieve) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [ite_eq_right]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply ite_eq_right
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms s.toBoundingSieve) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms s.toBoundingSieve) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms s.toBoundingSieve) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms s.toBoundingSieve) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [ite_eq_left hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [ite_eq_left h, ite_eq_left h]
      exact (mul_le_of_le_one_left (abs_nonneg <| (SelbergSieve.selbergWeights s) d2) (s.selberg_bound_weights d1)).trans
        (s.selberg_bound_weights d2)
    rw [ite_eq_right h, ite_eq_right h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| s.rem d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end


/- SelbergBounds -/
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem zeta_pos_of_prime : ∀ (p : ℕ), Nat.Prime p → (0:ℝ) < (↑ζ:ArithmeticFunction ℝ) p := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right (Nat.Prime.ne_zero hp)]
  norm_num

theorem zeta_lt_self_of_prime : ∀ (p : ℕ), Nat.Prime p → (↑ζ:ArithmeticFunction ℝ) p < (p:ℝ) := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right (Nat.Prime.ne_zero hp)]
  norm_num;
  exact Nat.succ_le_iff.mp (Nat.Prime.two_le hp)

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dite_eq_left hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dite_eq_right hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dite_eq_left hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dite_eq_right hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dite_eq_left hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dite_eq_left hp, dite_eq_left hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dite_eq_left hp]
    · rw [dite_eq_right hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

lemma sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

lemma Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [ite_eq_right, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end


/- BrunTitchmarsh -/
open Sieve SelbergSieve BoundingSieve
open Filter Asymptotics
open scoped Nat ArithmeticFunction BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega

noncomputable section
namespace BrunTitchmarsh

def primeInterSieve (x y z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := Finset.Icc (Nat.ceil x) (Nat.floor (x+y))
  prodPrimes := primorial (Nat.floor z)
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := y
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [ite_eq_right hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := z
  one_le_level := hz

def primesBetween (a b : ℝ) : ℕ :=
  (Finset.Icc (Nat.ceil a) (Nat.floor b)).filter Nat.Prime |>.card

variable (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)

open Classical in
theorem siftedSum_eq_card :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) =
      ((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  apply Sieve.siftedSum_eq
  · exact fun _ _ ↦ rfl
  · exact hz
  · rfl

open Classical in
theorem primesBetween_subset :
  (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter Nat.Prime ⊆
    (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z)) := by
  intro p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Finset.mem_union, and_imp]
  intro hx hxy hp
  by_cases hpz : p ≤ z
  · right
    rw [Nat.le_floor_iff (by linarith)]
    have := hp.ne_zero
    exact ⟨by omega, hpz⟩
  · refine Or.inl ⟨⟨hx, hxy⟩, fun q hq hqz ↦ ?_⟩
    rw [hp.dvd_iff_eq (hq.ne_one)]
    rintro rfl
    exact hpz hqz

theorem primesBetween_le_siftedSum_add :
    primesBetween x (x+y) ≤
      siftedSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) + z := by
  classical
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z))).card
  · rw [primesBetween]
    exact_mod_cast Finset.card_le_card (primesBetween_subset _ _ _)
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card +
      ↑(Finset.Icc 1 (Nat.floor z)).card
  · exact_mod_cast Finset.card_union_le _ _
  rw [siftedSum_eq_card]
  gcongr
  rw [Nat.card_Icc]
  simp only [add_tsub_cancel_right]
  apply Nat.floor_le
  linarith

section Remainder

theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right (Nat.le_floor hnb)⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b)).card =
      b / d - a / d := by
  rw [Ioc_filter_dvd_eq _ _ _ hd, Finset.card_image_of_injective _ <| mul_left_injective₀ hd,
    Nat.card_Ioc]

include hx in
theorem multSum_eq (d : ℕ) (hd : d ≠ 0) :
    multSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) := by
  unfold multSum
  rw [primeInterSieve]
  simp only [Finset.sum_boole, Nat.cast_inj]
  trans ↑(Finset.Ioc (Nat.ceil x - 1) (Nat.floor (x+y)) |>.filter (d ∣ ·) |>.card)
  · rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hx)]
  · rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hd]

include hx in
theorem rem_eq (d : ℕ) (hd : d ≠ 0) :
    rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) - (↑d)⁻¹ * y := by
  unfold rem
  rw [multSum_eq x y z hx hz d hd]
  simp [primeInterSieve, ite_eq_right hd]

theorem Nat.ceil_le_self_add_one (x : ℝ) (hx : 0 ≤ x) : Nat.ceil x ≤ x + 1 := by
  trans Nat.floor x + 1
  · exact_mod_cast Nat.ceil_le_floor_add_one x
  · gcongr
    exact Nat.floor_le hx

theorem floor_approx (x : ℝ) (hx : 0 ≤ x) :
    ∃ C, |C| ≤ 1 ∧ ↑((Nat.floor x)) = x + C := by
  use ↑(Nat.floor x) - x
  simp only [add_sub_cancel, and_true]
  rw [abs_le]
  refine ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx]⟩

theorem ceil_approx (x : ℝ) (hx : 0 ≤ x) : ∃ C, |C| ≤ 1 ∧ ↑((Nat.ceil x)) = x + C := by
  use ↑(Nat.ceil x) - x
  simp only [add_sub_cancel, and_true, abs_le]
  refine ⟨by linarith [Nat.le_ceil x], ?_⟩
  rw [tsub_le_iff_right, add_comm]
  exact Nat.ceil_le_self_add_one x hx

theorem nat_div_approx (a b : ℕ) : ∃ C, |C| ≤ 1 ∧ ↑(a/b) = (a/b : ℝ) + C := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact floor_approx (a/b:ℝ) (by positivity)

theorem floor_div_approx (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    ∃ C, |C| ≤ 2 ∧ ↑((Nat.floor x)/d) = x / d + C := by
  by_cases hd : d = 0
  · simp [hd]
  · obtain ⟨C₁, hC₁_le, hC₁⟩ := nat_div_approx (Nat.floor x) d
    obtain ⟨C₂, hC₂_le, hC₂⟩ := floor_approx x hx
    rw [hC₁, hC₂]
    refine ⟨C₁ + C₂/d, ?_, by ring⟩
    have : |C₁ + C₂/d| ≤ |C₁| + |C₂/d| := abs_add_le C₁ (C₂ / ↑d)
    have : |C₂/d| ≤ |C₂| := by
      rw [abs_div]
      refine div_le_self (abs_nonneg C₂) ?_
      simp only [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith

include hx hy in
theorem abs_rem_le {d : ℕ} (hd : d ≠ 0) :
    |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| ≤ 5 := by
  rw [rem_eq _ _ _ hx hz _ hd]
  have hpush : ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) =
      (↑(⌊x + y⌋₊ / d) - ↑((⌈x⌉₊ - 1) / d) : ℝ) := by
    rw [Nat.cast_sub]
    gcongr
    rw [Nat.le_floor_iff, ← add_le_add_iff_right 1]
    · rw_mod_cast [Nat.sub_add_cancel (by simp [hx])]
      linarith [Nat.ceil_le_self_add_one x (le_of_lt hx)]
    linarith
  rw [hpush]
  obtain ⟨C₁, hC₁_le, hC₁⟩ := floor_div_approx (x + y) (by linarith) d
  obtain ⟨C₂, hC₂_le, hC₂⟩ := nat_div_approx (Nat.ceil x - 1) d
  obtain ⟨C₃, hC₃_le, hC₃⟩ := ceil_approx (x) (by linarith)
  rw [hC₁, hC₂, Nat.cast_sub, hC₃]
  · ring_nf
    rw [(by ring_nf : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + C₁ - C₂| = |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)|)]
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)| ≤
        |(↑d)⁻¹ - (↑d)⁻¹ * C₃| + |C₁ - C₂| := abs_add_le _ _
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃| ≤
        |(↑d)⁻¹| + |(↑d)⁻¹ * C₃| := abs_sub _ _
    have : |C₁ - C₂| ≤ |C₁| + |C₂| := abs_sub _ _
    have : |(d:ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv, Nat.abs_cast]
      exact Nat.cast_inv_le_one _
    have : |(↑d)⁻¹ * C₃| ≤ |C₃| := by
      rw [inv_mul_eq_div, abs_div]
      refine div_le_self (abs_nonneg _) ?_
      rw [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith
  · simp [hx]

end Remainder

theorem boudingSum_ge : (primeInterSieve x y z hz).selbergBoundingSum ≥ Real.log z / 2 := by
  apply boundingSum_ge_log
  · exact rfl
  · intro p hpp hp
    erw [prime_dvd_primorial_iff]
    · exact Nat.le_floor hp
    · exact hpp

include hx hy in
theorem primeSieve_rem_sum_le :
    ∑ d ∈ (primeInterSieve x y z hz).prodPrimes.divisors,
        (if (d : ℝ) ≤ z then (3:ℝ) ^ ω d *
          |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| else 0)
      ≤ 5 * z * (1 + Real.log z) ^ 3 := by
  refine rem_sum_le_of_const (primeInterSieve x y z hz) 5 (fun d hd ↦ ?_)
  apply abs_rem_le _ _ _ <;> linarith

include hx hy in
theorem siftedSum_le (hz : 1 < z) :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z (le_of_lt hz)))
      ≤ 2 * y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
  apply le_trans (SelbergSieve.selberg_bound_simple ..)
  calc _ ≤ y / (Real.log z / 2) + 5 * z * (1 + Real.log z) ^ 3 := ?_
       _ = _ := by ring
  gcongr
  · linarith [Real.log_pos hz]
  · rfl
  · exact boudingSum_ge _ _ _ _
  · exact primeSieve_rem_sum_le x y z hx hy _

include hx hy in
theorem primesBetween_le (hz : 1 < z) :
    primesBetween x (x+y) ≤ 2 * y / Real.log z + 6 * z * (1 + Real.log z) ^ 3 := by
  have : z ≤ z * (1 + Real.log z) ^ 3 := by
    apply le_mul_of_one_le_right
    · linarith
    · apply one_le_pow₀
      linarith [Real.log_nonneg (by linarith)]
  linarith [siftedSum_le _ _ _ hx hy hz, primesBetween_le_siftedSum_add x y z hz.le]

end BrunTitchmarsh
end
end

section

namespace MertensPrimeWindow
open Real ExplicitReciprocalTail

theorem sieve_bound : SieveBound := by
  intro a y z ha hy hz
  exact BrunTitchmarsh.primesBetween_le a y z ha hy hz

theorem short_window_leak {L u : ℝ} (hL : 100 ≤ L)
    (hu : 0 < u) (hε : u ≤ 1.1e-5) :
    L*(primeSum (exp (L+u)) - strictSum (exp L)) ≤ 3.12507*u + 3.83e-8 :=
  normalized_leak sieve_bound hL hu hε
end MertensPrimeWindow
end

section

namespace WeightedSecondAbel
open Real Finset GoldbachMertensSource

theorem mangoldt_error_le_prime_error (x : ℝ) : E₂Λ x ≤ E₂p x := by
  have hpos (n : ℕ) : 0 ≤ M_eq_f n := by
    unfold M_eq_f
    by_cases hn : n.Prime
    · simp [hn]
    · simp only [hn,not_false_eq_true,ite_true]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have hs := M_eq_f.HasSum.summable.sum_le_tsum (Ioc 0 ⌊x⌋₊) (fun n _ => hpos n)
  rw [M_eq_f.HasSum.tsum_eq] at hs
  linarith only [hs,E₂Λ_sub_E₂p_eq x]

end WeightedSecondAbel
end

section

namespace MertensBox
open Real MeasureTheory Finset ExplicitReciprocalTail GoldbachMertensSource

noncomputable def scaledError (y : ℝ) : ℝ := y * E₂Λ (exp y)

theorem scaled_error_intervals : OnIntervals scaledError := by
  let A := fun y : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊exp y⌋₊,
    ArithmeticFunction.vonMangoldt n / ((n:ℝ)*log (n:ℝ))
  have hm : Monotone A := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono (exp_le_exp.mpr hab))
    · intro i _ _
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have he : scaledError = fun y : ℝ => y*A y-(y*log y)-y*GoldbachMertensSource.γ := by
    funext y
    unfold scaledError E₂Λ
    rw [log_exp]
    dsimp only [A]
    ring
  rw [he]
  intro a b
  have ha : IntervalIntegrable (fun y : ℝ => y*A y) volume a b :=
    (hm.intervalIntegrable ..).continuousOn_mul continuous_id.continuousOn
  exact (ha.sub (continuous_mul_log.intervalIntegrable ..)).sub
    ((continuous_id.mul continuous_const).intervalIntegrable ..)

private theorem jensen_point {L y : ℝ} (hL : 0<L) (hy : 0<y) :
    y*log L + (y-L) ≤ y*log y := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hL hy)) hy.le
  rw [log_div hL.ne' hy.ne'] at h
  have he : (L/y-1)*y = L-y := by field_simp
  rw [he] at h
  linarith only [h]

/-- Transfer a signed average of the Mangoldt remainder to the strict prime sum.
The shift d includes zero, and a possible prime exactly at exp L is charged. -/
theorem strict_from_box_prices {k : ℕ} {h L d A B price fee : ℝ} (hh : 0<h) (hL : 100≤L)
    (hd : 0≤d) (hd' : d≤1) (hr : k*h≤1.1e-5)
    (hprice : 0 ≤ price) (hfee : 0 ≤ fee)
    (hleak : ∀ y : ℝ, y ≤ L+1.1e-5 →
      L*(primeSum (exp y)-strictSum (exp L)) ≤ price*max (y-L) 0+fee)
    (hs : -A ≤ boxes h scaledError k (L-d))
    (hm : boxes h (fun y : ℝ => max (y-L) 0) k (L-d) ≤ B)
    (budget : L*(A+d+(1+k*h/L)*(price*B+fee)) ≤ (2964e-9:ℝ)*(L-d)) :
    log L+mertensConstant-2964e-9/L ≤ strictSum (exp L) := by
  let C := strictSum (exp L)-mertensConstant-log L
  let r := (k:ℝ)*h
  let p := 1+r/L
  let q := fun y : ℝ => max (y-L) 0
  have hLp : 0<L := by linarith only [hL]
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hp : 0≤p := by dsimp [p]; positivity
  have hq (y : ℝ) : 0≤q y := le_max_right _ _
  have hg : Continuous (fun y : ℝ => (C-1)*y+(L+p*fee)+(p*price)*q y) := by
    dsimp [q]; fun_prop
  have hmono := boxes_mono hh scaled_error_intervals (fun a b => hg.intervalIntegrable a b) k (L-d) (by
    intro y hy
    have hlo : 0<y := by dsimp only [r] at hr0; linarith only [hy.1, hL, hd',hr]
    have hhi : y ≤ L+1.1e-5 := by linarith only [hy.2,hd,hr]
    have hp' : y/L ≤ p := by
      apply (div_le_iff₀ hLp).mpr
      dsimp only [p,r]
      rw [add_mul,div_mul_cancel₀ _ hLp.ne',one_mul]
      linarith only [hy.2,hd]
    have hleak := hleak y hhi
    have h1 := mul_le_mul_of_nonneg_left hleak (div_nonneg hlo.le hLp.le)
    have h2 := mul_le_mul_of_nonneg_right hp' (show 0≤price*q y+fee by positivity)
    have he : y/L*(L*(primeSum (exp y)-strictSum (exp L))) = y*(primeSum (exp y)-strictSum (exp L)) := by field_simp
    rw [he] at h1
    change _ ≤ y/L*(price*q y+fee) at h1
    have h3 := h1.trans h2
    have hcomp := WeightedSecondAbel.mangoldt_error_le_prime_error (exp y)
    change E₂Λ (exp y) ≤ primeSum (exp y)-log (log (exp y))-M at hcomp
    rw [log_exp,←ExplicitReciprocalTail.constant_eq] at hcomp
    have h4 := mul_le_mul_of_nonneg_left hcomp hlo.le
    change y*E₂Λ (exp y) ≤ _
    dsimp only [C]
    nlinarith only [h3,h4,jensen_point hLp hlo])
  let T := L+p*fee
  have hlin : boxes h (fun y : ℝ => (C-1)*y+(L+p*fee)+(p*price)*q y) k (L-d) =
      (C-1)*(L-d)+T+(p*price)*boxes h q k (L-d) := by
    have hi : OnIntervals (fun y : ℝ => (C-1)*y) := fun a b =>
      (continuous_const.mul continuous_id).intervalIntegrable a b
    have hqint : OnIntervals (fun y : ℝ => (p*price)*q y) := fun a b =>
      (show Continuous (fun y : ℝ => (p*price)*q y) by dsimp [q]; fun_prop).intervalIntegrable a b
    rw [boxes_add (fun a b => (hi a b).add intervalIntegrable_const) hqint,
      boxes_add hi (fun _ _ => intervalIntegrable_const), boxes_scale, boxes_const hh,boxes_scale]
    change (C-1)*boxes h id k (L-d)+T+_ = _
    rw [boxes_id hh]
  rw [hlin] at hmono
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤p*price by positivity)
  have hm0 : (L-d)*C ≥ -(A+d+p*(price*B+fee)) := by
    dsimp only [T] at hmono
    change _ * boxes h q k (L-d) ≤ _ at hm'
    nlinarith only [hs.trans hmono,hm']
  have hld : 0<L-d := by linarith only [hL,hd']
  have hres := mul_le_mul_of_nonneg_left hm0 hLp.le
  change _ ≤ _ at hres
  have hb : -2964e-9 ≤ L*C := by
    apply le_of_mul_le_mul_right (a:=L-d) _ hld
    change L*(A+d+p*(price*B+fee)) ≤ _ at budget
    nlinarith only [hres,budget]
  have hlast := (div_le_iff₀ hLp).mpr (show -(2964e-9:ℝ) ≤ C*L by linarith only [hb])
  dsimp only [C] at hlast
  rw [neg_div] at hlast
  linarith only [hlast]

theorem strict_from_boxes {k : ℕ} {h L d A B : ℝ} (hh : 0<h) (hL : 100≤L)
    (hd : 0≤d) (hd' : d≤1) (hr : k*h≤1.1e-5)
    (hs : -A ≤ boxes h scaledError k (L-d))
    (hm : boxes h (fun y : ℝ => max (y-L) 0) k (L-d) ≤ B)
    (budget : L*(A+d+(1+k*h/L)*(3.12507*B+3.83e-8)) ≤ (2964e-9:ℝ)*(L-d)) :
    log L+mertensConstant-2964e-9/L ≤ strictSum (exp L) :=
  strict_from_box_prices hh hL hd hd' hr (by norm_num) (by norm_num)
    (fun _ => SmoothedMertensTransfer.leak_small_window MertensPrimeWindow.sieve_bound hL) hs hm budget

end MertensBox
end

section

namespace MertensE064
open Real MeasureTheory MertensBox

/-- Two shifted boxes control the actual (scaled) Mangoldt remainder using
one common zero-measure budget for all three Abel terms. -/
theorem averaged_error {center : ℝ} (hc : 1499 ≤ center-2*halfWidth) :
    -(1.218e-6+1e-25) ≤ boxes halfWidth scaledError 2 center := by
  let U := center-2*halfWidth
  let A := ∑' z,modeWeight U z
  let T := (∑' z,damp U z)/1499+4.1*(∑' z,osc U z)
  let R := (4/1499+8.4)*exp (-U)
  have hU : 1499≤U := hc
  have hh : 0<halfWidth := by norm_num [halfWidth]
  obtain ⟨hs,hjoint⟩ := joint_spectrum hU
  have hj : A+T ≤ 1.218e-6 := by dsimp only [A,T]; linarith only [hjoint]
  have hlog : log 2 ≤ center-((1:ℝ)+1)*halfWidth := by
    linarith only [hc,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hfinite (F : Finset CriticalZero) : |∑ z∈F,(averagedMode halfWidth 2 center z).re| ≤ A := by
    calc _ ≤ ∑ z∈F,|(averagedMode halfWidth 2 center z).re| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ z∈F,modeWeight U z := Finset.sum_le_sum (fun z _ => by
           apply (Complex.abs_re_le_norm _).trans
           simpa only [modeWeight,damp,U,mul_comm (z.val.re-1) (center-2*halfWidth)] using mode_bound center z)
         _ ≤ A := hs.sum_le_tsum F (fun z _ => modeWeight_nonneg U z)
  have hmain := averaged_principal hh 1 center A hlog hfinite
  simp only [Nat.cast_one,one_add_one_eq_two] at hmain
  change |boxes halfWidth (fun v => logRate v+3*logQ v) 2 center| ≤ A+(1/halfWidth+3)*(4*exp (-U)) at hmain
  let f := fun v => logRate v+3*logQ v
  have hfi : OnIntervals f := fun s t => (logRate_integrable s t).add ((logQ_continuous.intervalIntegrable s t).const_mul 3)
  have hci : OnIntervals (fun _ : ℝ => -(T+R)) := fun _ _ => intervalIntegrable_const
  have hbox := boxes_mono hh (fun s t => (hfi s t).add (hci s t)) scaled_error_intervals 2 center (by
    intro v hv
    have huv : U ≤ v := by simpa only [Nat.cast_ofNat,U] using hv.1
    have hm := signed_abel_lower_e064_uniform hU huv
    change f v + -(T+R) ≤ scaledError v
    dsimp only [T,R,f,scaledError]
    linarith only [hm])
  rw [boxes_add hfi hci,boxes_const hh] at hbox
  have he : exp (-U) ≤ exp (-99) := exp_le_exp.mpr (by linarith only [hU])
  have hre : (1/halfWidth+3)*(4*exp (-U))+R ≤ 1e-25 := by
    apply le_trans _ residual_bound
    dsimp only [R]
    calc _ = (4*(1/halfWidth+3)+4/1499+8.4)*exp (-U) := by ring
         _ ≤ (4*(1/halfWidth+3)+4/1499+8.4)*exp (-99) := mul_le_mul_of_nonneg_left he (by norm_num [halfWidth])
         _ ≤ 4*exp (-99)*(1/a+3+1/99+2.1) := by dsimp [halfWidth,a]; nlinarith only [exp_pos (-99)]
  change boxes halfWidth f 2 center+(-(T+R)) ≤ _ at hbox
  change |boxes halfWidth f 2 center| ≤ _ at hmain
  calc -(1.218e-6+1e-25) ≤ -((A+T)+((1/halfWidth+3)*(4*exp (-U))+R)) :=
         neg_le_neg (add_le_add hj hre)
       _ = -(A+(1/halfWidth+3)*(4*exp (-U)))+(-(T+R)) := by ring
       _ ≤ boxes halfWidth f 2 center+(-(T+R)) := add_le_add_left (abs_le.mp hmain).1 _
       _ ≤ _ := hbox

end MertensE064

namespace Mertens1500
open MertensBox

theorem averaged_error {L : ℝ} (hL : 1500 ≤ L) :
    -(1.221e-6:ℝ) ≤ boxes (2.5e-6:ℝ) scaledError 2 L := by
  have hh : 1499 ≤ L-2*MertensE064.halfWidth := by
    dsimp [MertensE064.halfWidth]; linarith only [hL]
  exact (by norm_num : -(1.221e-6:ℝ) ≤ -(1.218e-6+1e-25)).trans (MertensE064.averaged_error hh)

end Mertens1500
end

section

namespace MertensBox
open Real ExplicitReciprocalTail

private theorem sieve_remainder_1500 {L : ℝ} (hL : 1500 ≤ L) :
    6*L*(1+0.96*L)^3*exp (-((1-0.96)*L)) ≤ 1e-12 := by
  have hp : 0 < L := by linarith only [hL]
  have hpoly : 6*L*(1+0.96*L)^3 ≤ (6*1500^4)*(L/1500)^4 := by
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 1+0.96*L)
      (by linarith only [hL] : 1+0.96*L ≤ L) 3
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 6*L by positivity)]
  have hscale : (L/1500)^4 ≤ exp (0.04*(L-1500)) := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤L/1500)
      (show L/1500 ≤ exp (L/1500-1) by linarith only [add_one_le_exp (L/1500-1)]) 4
    calc _ ≤ _ := hh
         _ = exp (4*(L/1500-1)) := by rw [←exp_nat_mul]; norm_num
         _ ≤ _ := exp_le_exp.mpr (by linarith only [hL])
  have h60 : (6*1500^4:ℝ)*exp (-60) ≤ 1e-12 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
      (by linarith only [exp_one_gt_d9] : (2.7:ℝ)≤exp 1) 60
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith only [he]
  calc _ ≤ ((6*1500^4)*(L/1500)^4)*exp (-((1-0.96)*L)) :=
           mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
       _ ≤ ((6*1500^4)*exp (0.04*(L-1500)))*exp (-((1-0.96)*L)) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (exp_pos _).le
       _ = (6*1500^4)*exp (-60) := by rw [mul_assoc,←exp_add]; congr 2 <;> ring
       _ ≤ _ := h60

theorem leak_1500 {L y : ℝ} (hL : 1500≤L) (hy : y≤L+1.1e-5) :
    L*(primeSum (exp y)-strictSum (exp L)) ≤ 2.0834*max (y-L) 0+1e-12 := by
  have hp : 0 < L := by linarith only [hL]
  rcases lt_trichotomy y L with hl|he|hg
  · have h := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr
      (SmoothedMertensTransfer.inclusive_le_strict (exp_pos y).le (exp_lt_exp.mpr hl)))
    exact h.trans (by positivity)
  · subst y
    have h := (strict_endpoints (exp L) (exp_pos L)).2
    have h' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith only [h]) :
      primeSum (exp L)-strictSum (exp L) ≤ 1/exp L) hp.le
    have hpow : L^6/720 ≤ exp L := by
      convert pow_div_factorial_le_exp L hp.le 6 using 1 <;> norm_num [Nat.factorial]
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1500) hL 5
    have hr : L/exp L ≤ 1e-12 := by
      apply (div_le_iff₀ (exp_pos _)).mpr
      nlinarith only [hpow,mul_le_mul_of_nonneg_right h5 hp.le,hp]
    simp only [sub_self,max_self,mul_zero,zero_add]
    simpa only [one_div,mul_inv_rev,div_eq_mul_inv] using h'.trans (by simpa only [one_div,div_eq_mul_inv,one_mul] using hr)
  · have h := MertensPrimeWindow.normalized_leak_parameters (α:=0.96) MertensPrimeWindow.sieve_bound
        hp (by norm_num) (sub_pos.mpr hg) (show y-L≤1.1e-5 by linarith only [hy])
        (C:=2.0834) (by norm_num) (sieve_remainder_1500 hL)
    rw [show L+(y-L)=y by ring] at h
    simpa only [max_eq_left (sub_nonneg.mpr hg.le)] using h

end MertensBox
end

section

namespace MertensBox
open Real MeasureTheory Set

private theorem clipped_integral (n : ℕ) (hn : n≠0) {c a b : ℝ}
    (hac : a≤c) (hab : a≤b) :
    (∫ t in a..b, (max (t-c) 0)^n) = (max (b-c) 0)^(n+1)/(n+1:ℝ) := by
  have hc : Continuous (fun t : ℝ => (max (t-c) 0)^n) := by fun_prop
  have hzero (r : ℝ) (har : a≤r) (hrc : r≤c) :
      (∫ t in a..r, (max (t-c) 0)^n) = 0 := by
    calc _ = ∫ _ in a..r, (0:ℝ) := by
           apply intervalIntegral.integral_congr
           intro t ht
           rw [uIcc_of_le har] at ht
           simp [max_eq_right (show t-c≤0 by linarith only [ht.2,hrc]),hn]
         _ = _ := by simp
  by_cases hbc : b≤c
  · rw [hzero b hab hbc,max_eq_right (by linarith : b-c≤0)]; simp
  have hcb : c≤b := le_of_not_ge hbc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a c)
    (hc.intervalIntegrable c b),hzero c hac le_rfl,zero_add,max_eq_left (sub_nonneg.mpr hcb)]
  have he : (∫ t in c..b, (max (t-c) 0)^n) = ∫ t in c..b, (t-c)^n := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcb] at ht
    change (max (t-c) 0)^n = (t-c)^n
    rw [max_eq_left (sub_nonneg.mpr ht.1)]
  rw [he]
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (s-c)^(n+1)/((n:ℝ)+1)) ((t-c)^n) t := by
    convert (((hasDerivAt_id t).sub_const c).pow (n+1)).div_const ((n:ℝ)+1) using 1
    <;> first | rfl | (norm_num; field_simp <;> ring)
  simpa only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_div,sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t : ℝ => (t-c)^n) by fun_prop).intervalIntegrable c b)

theorem boxes_two_positive {h d : ℝ} (hh : 0<h) (hd : 0≤d) (hd' : d≤2*h) (L : ℝ) :
    boxes h (fun y => max (y-L) 0) 2 (L-d) = (2*h-d)^3/(24*h^2) := by
  let a := L-d-h
  let b := L-d+h
  have hab : a≤b := by dsimp [a,b]; linarith
  have ha : a ≤ L-h := by dsimp [a]; linarith
  have hb : L-h ≤ b := by dsimp [b]; linarith
  have hi : (∫ t in a..b, box h (fun y => max (y-L) 0) t) =
      ∫ t in a..b, ((2*h)⁻¹/2)*(max (t-(L-h)) 0)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht' : t-h≤L := by dsimp [b] at ht; linarith only [ht.2,hd]
    have H := clipped_integral 1 (by decide) ht' (by linarith : t-h≤t+h)
    norm_num only [pow_one,Nat.cast_one] at H
    unfold box
    rw [smul_eq_mul,H,show t+h-L=t-(L-h) by ring]; ring
  change (2*h)⁻¹ * (∫ t in a..b, box h (fun y => max (y-L) 0) t) = _
  rw [hi,intervalIntegral.integral_const_mul,clipped_integral 2 (by decide) ha hab,
    max_eq_left (sub_nonneg.mpr hb)]
  dsimp only [b]
  norm_num
  field_simp <;> ring

theorem boxes_positive_bound {h s : ℝ} (hh : 0<h) (hs : 0<s)
    (L d : ℝ) (k : ℕ) :
    boxes h (fun y => max (y-L) 0) k (L-d) ≤
      ((s-d)^2+(k:ℝ)*h^2/3)/(4*s) := by
  let f := fun y : ℝ => max (y-L) 0
  let g := fun y : ℝ => (4*s)⁻¹*(y-(L-s))^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hb := boxes_mono hh (f:=f) (g:=g) (fun a b => hf.intervalIntegrable a b)
    (fun a b => hg.intervalIntegrable a b) k (L-d) (by
      intro t _
      dsimp only [f,g]
      apply max_le
      · rw [← div_eq_inv_mul]
        apply (le_div_iff₀ (by positivity : 0<4*s)).mpr
        nlinarith only [sq_nonneg (t-L-s)]
      · positivity)
  apply hb.trans_eq
  dsimp only [g]
  rw [boxes_scale,boxes_variance hh]
  ring

end MertensBox
end

section


namespace Mertens1500
open Real Finset ExplicitReciprocalTail MertensBox

/-- At this smoothing scale the two-box positive-part moment is exactly a/3.
This leaves 1.221e-6 for the lower signed Mangoldt average. -/
theorem strict_of_average {L : ℝ} (hL : 1500≤L)
    (ha : -(1.221e-6:ℝ) ≤ boxes (2.5e-6:ℝ) scaledError 2 L) :
    log L + mertensConstant - 2964e-9/L ≤ strictSum (exp L) := by
  let h : ℝ := 2.5e-6
  have hh : 0<h := by norm_num [h]
  have hp : 0<L := by linarith only [hL]
  apply strict_from_box_prices (k:=2) (h:=h) (d:=0) (A:=1.221e-6) (B:=h/3)
    (price:=2.0834) (fee:=1e-12) hh (by linarith only [hL]) le_rfl (by norm_num)
    (by norm_num [h]) (by norm_num) (by norm_num) (fun _ => leak_1500 hL)
  · simpa only [sub_zero,h] using ha
  · have hM := boxes_two_positive hh (by norm_num : (0:ℝ)≤0)
        (by dsimp [h]; norm_num : (0:ℝ)≤2*h) L
    rw [hM]
    norm_num [h]
  · have hfrac : (2:ℝ)*h/L ≤ 1e-8 := (div_le_iff₀ hp).mpr (by dsimp [h]; linarith only [hL])
    have hcost : 0≤2.0834*(h/3)+1e-12 := by norm_num [h]
    have he := mul_le_mul_of_nonneg_right (show 1+2*h/L ≤ 1.00000001 by linarith only [hfrac]) hcost
    have hfull : 1.221e-6+(1+2*h/L)*(2.0834*(h/3)+1e-12) ≤ 2964e-9 := by
      calc _ ≤ 1.221e-6+1.00000001*(2.0834*(h/3)+1e-12) := by linarith only [he]
           _ ≤ _ := by norm_num [h]
    simp only [Nat.cast_ofNat,add_zero,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hfull hp.le]

end Mertens1500
end

section

namespace Mertens1500
open Real Finset ExplicitReciprocalTail

theorem strict_mertens {x : ℝ} (hx : 0<x) (hL : 1500 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
      ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ)))-
      2964e-9/log x ≤ ∑ p ∈ range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  simpa only [mertensConstant,strictSum,exp_log hx] using
    strict_of_average hL (averaged_error hL)

end Mertens1500
end

section

theorem Conjectures.Cuts.Taske0642c0612ab97c54e59d181 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → (1500 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (2250 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x7 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7) := by
  dsimp only
  intro x hx _ hL _
  exact Mertens1500.strict_mertens ((Real.exp_pos 100).trans hx) hL

end
