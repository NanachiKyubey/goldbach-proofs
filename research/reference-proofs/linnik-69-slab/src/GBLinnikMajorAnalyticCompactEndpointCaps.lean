import GBLinnikMajorAnalyticCompactFirstCharge
import GBLinnikMajorAnalyticCompactRowScale

namespace GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowScale
open GBLinnikMajorAnalyticCompactFirstCharge (log_bound_pow_two)
open GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactNormalization
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticPoissonActual (D)
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)

structure Caps where
  qlog : ℕ
  qulog : ℕ
  ulog : ℕ
  nlog : ℕ
  su : ℚ
  rt : ℚ
  sl : ℚ
  sn : ℚ
  ps : ℚ
  base : ℚ
  deltaLo : ℚ
  sw : ℚ
  deriving DecidableEq, Repr

def logCeil (k : ℕ) : ℚ := k*0.6931471808

def wq (c : Caps) : ℚ := 1.298*(1+logCeil c.qlog/2)

def budgetLoc (c : Caps) (k : ℕ) : ℚ :=
  (2.0069*4.46)*c.su*(logCeil k+2) +
  10.81*(15*(logCeil c.nlog+5))*c.su*c.rt*c.sl

def jg (r : Row) (c : Caps) : ℚ :=
  (1.415*(((r.Q+1)/2:ℕ):ℚ)*budgetLoc c c.qulog + c.ps)/c.base

def jl (c : Caps) : ℚ :=
  (1.415*budgetLoc c c.ulog+1.415*c.sl*(3*logCeil c.nlog*c.sn))/c.base

def betaCap (c : Caps) : ℚ :=
  (1.15*4)/(15*3.14^2*(1-1/c.deltaLo^2)^2*c.deltaLo^5)+1/(10^30)

def allCost (r : Row) (c : Caps) : ℚ := 2*c.sw*jg r c+(jg r c)^2+wq c*betaCap c
def oneCost (c : Caps) : ℚ := 2*jl c+(jl c)^2+betaCap c

def cert (r : Row) (c : Caps) : Prop :=
  (r.Q:ℚ)≤2^c.qlog ∧ (r.Q:ℚ)*r.capU≤2^c.qulog ∧ r.capU≤2^c.ulog ∧
  r.hi≤2^c.nlog ∧ 0≤c.su ∧ r.capU≤c.su^2 ∧
  0≤c.rt ∧ (r.hi:ℚ)/(6/5)≤c.rt^4 ∧
  0≤c.sl ∧ 2*r.delta≤c.sl^2*r.lo ∧
  0≤c.sn ∧ (r.hi:ℚ)≤c.sn^2 ∧
  0≤c.ps ∧ 1.4262*logCeil c.nlog*c.sn≤c.ps^2 ∧
  0<c.base ∧ c.base^2≤(3/4:ℚ)*r.lo ∧
  1<c.deltaLo ∧ c.deltaLo≤r.delta ∧
  0≤c.sw ∧ wq c≤c.sw^2

instance (r : Row) (c : Caps) : Decidable (cert r c) := by unfold cert; infer_instance

lemma cast_logCeil (k : ℕ) : (logCeil k:ℝ) = (k:ℝ)*0.6931471808 := by
  unfold logCeil
  push_cast
  norm_num

lemma local_cap {N Q : ℕ} [NeZero Q] {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hYU : (Q:ℝ)*U≤Y) {a v h t s : ℝ}
    (hLog : Real.log ((Q:ℝ)*U) ≤a) (hY : Real.log Y≤v)
    (hu : √U≤h) (ht : (paramN N)^(-(1/4:ℝ))≤t) (hs : √(2*L)≤s) :
    localBound N Q L U Y≤(2.0069*4.46)*h*(a+2)+10.81*(15*(v+5))*h*t*s := by
  have h0 : 0≤U := by linarith
  have hN : 0≤(paramN N)^(-(1/4:ℝ)) := by unfold paramN; positivity
  have h1 : (1:ℝ)≤Q := by exact_mod_cast NeZero.pos Q
  have hq : 1≤(Q:ℝ)*U := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0]
  have hY0 := Real.log_nonneg (hq.trans hYU)
  have hq0 := Real.log_nonneg hq
  have hD0 : 0≤D Q U 0 := by unfold D; linarith
  have hD1 : D Q U 0≤a+2 := by unfold D; linarith
  have hC : √(19.8664:ℝ)≤4.46 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hP : (6*(4*√(2:ℝ))/Real.pi)≤10.81 := by
    apply (div_le_iff₀ Real.pi_pos).2
    have hh : √(2:ℝ)≤1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith [Real.pi_gt_d2]
  have hh0 := (Real.sqrt_nonneg U).trans hu
  have ht0 := hN.trans ht
  unfold localBound
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_left hC (show (0:ℝ)≤2.0069 by norm_num)
    have hh' := mul_le_mul hh hu (Real.sqrt_nonneg _) (by norm_num)
    exact mul_le_mul hh' hD1 hD0 (by positivity)
  · have hv : 15*(Real.log Y+5)≤15*(v+5) := by linarith
    have hv0 : 0≤15*(Real.log Y+5) := by linarith
    have hv1 : 0≤15*(v+5) := hv0.trans hv
    have hh := mul_le_mul hP hv hv0 (show (0:ℝ)≤10.81 by norm_num)
    have hh' := mul_le_mul hh hu (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hv1)
    have hh'' := mul_le_mul hh' ht hN (by positivity)
    exact mul_le_mul hh'' hs (Real.sqrt_nonneg _) (by positivity)

lemma beta_cap {d e : ℝ} (h : 1<e) (he : e≤d) :
    betaUnit d ≤ (1.15*4)/(15*3.14^2*(1-1/e^2)^2*e^5)+1/(10^30) := by
  have hE : 0<e := by linarith
  have hD : 0<d := hE.trans_le he
  have hEE : 1<e^2 := by nlinarith [(sq_nonneg (e-1))]
  have h1 : 0<1-1/e^2 := sub_pos.mpr ((div_lt_one (by positivity)).2 hEE)
  have hp : 1-1/e^2≤1-1/d^2 := by
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hE.le he 2)
  have hp' : 0<1-1/d^2 := h1.trans_le hp
  have hPi : (3.14:ℝ)^2≤Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hPi (by norm_num : (0:ℝ)≤15))
    (pow_le_pow_left₀ h1.le hp 2) (sq_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (pow_le_pow_left₀ hE.le he 5) (by positivity) (by positivity)
  unfold betaUnit
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
  · norm_num [zpow_neg]

end GBLinnikMajorAnalyticCompactEndpointCaps
