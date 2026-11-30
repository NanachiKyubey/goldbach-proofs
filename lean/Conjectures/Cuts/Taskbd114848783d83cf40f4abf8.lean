import Mathlib

/-
The bounds for the logarithmic integral, the endpoint certificates and the
monotonicity argument are adapted from Qmhou, Apache-2.0, upstream revision
bb1f991e8a5b20d6883f14d3db7aa0baefbd5440. The retained blocks reach
253279. The final argument restricts their real-variable estimate to 250000.
-/
namespace SchoenfeldPiQuarterMillion

section SchoenPart0

open Filter Real
open scoped Topology
noncomputable section GammaInput
namespace GammaCertificate

private def c (b : Bool) (t : ℝ) : ℝ :=
  -t/2+t^2/12-(if b then t^4/120 else 0)
private def cp (b : Bool) (t : ℝ) : ℝ :=
  -1/2+t/6-(if b then t^3/30 else 0)
private theorem dc (b : Bool) (t : ℝ) : HasDerivAt (c b) (cp b t) t := by
  have h := hasDerivAt_id t
  cases b
  · convert (((h.neg.div_const 2).add ((h.pow 2).div_const 12)).sub (hasDerivAt_const t (0 : ℝ))) using 1
    · funext x; rfl
    · simp [cp]; ring
  · convert (((h.neg.div_const 2).add ((h.pow 2).div_const 12)).sub ((h.pow 4).div_const 120)) using 1
    · funext x; rfl
    · simp [cp]; ring

private def gap (b : Bool) (t : ℝ) :=
  t/(1+t) - log (1+t) + c b (t/(1+t)) - c b t
private def gp (b : Bool) (t : ℝ) :=
  if b then t^6*(5+5*t+t^2)/(30*(1+t)^5) else -t^4/(6*(1+t)^3)

private theorem dg (b : Bool) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (gap b) (gp b t) t := by
  have hn : 1+t ≠ 0 := by positivity
  have h := hasDerivAt_id t
  have h1 := h.const_add 1
  have hu := h.div h1 hn
  convert (((hu.sub (h1.log hn)).add ((dc b _).comp t hu)).sub (dc b t)) using 1
  · funext x; rfl
  · cases b <;> simp [gp,cp,Pi.div_apply] <;> field_simp <;> ring

private theorem gsign (t : ℝ) (ht : 0 ≤ t) : gap false t ≤ 0 ∧ 0 ≤ gap true t := by
  have hcont (b : Bool) : ContinuousOn (gap b) (Set.Ici 0) := fun x hx => (dg b x hx).continuousAt.continuousWithinAt
  have hd (b : Bool) (x : ℝ) (hx : x ∈ interior (Set.Ici (0 : ℝ))) :=
    (dg b x (interior_subset hx)).hasDerivWithinAt (s := interior (Set.Ici (0 : ℝ)))
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) (hcont false) (hd false) (by
    intro x hx; have h : 0 ≤ x := interior_subset hx; change -x^4/(6*(1+x)^3) ≤ 0; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) (hcont true) (hd true) (by
    intro x hx; have h : 0 ≤ x := interior_subset hx; simp only [gp, ↓reduceIte]; positivity)
  exact ⟨by simpa [gap,c] using ha (show (0 : ℝ) ∈ Set.Ici 0 from by simp) ht ht,
    by simpa [gap,c] using hm (show (0 : ℝ) ∈ Set.Ici 0 from by simp) ht ht⟩

private def f (b : Bool) (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ)-log (n+1)+c b (1/(n+1))

private theorem diff (b : Bool) (n : ℕ) : f b (n+1) - f b n = gap b (1/(n+1)) := by
  let x : ℝ := n+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < x+1 := by positivity
  have hl : log (x+1) - log x = log (1+1/x) := by
    rw [← log_div hy.ne' hx.ne']; congr 1; field_simp
  have hr : (1/x)/(1+1/x) = 1/(x+1) := by field_simp
  simp only [f,gap, harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
  change (↑(harmonic (n+1)) + (x+1)⁻¹ - log (x+1) + c b (1/(x+1))) -
    (↑(harmonic (n+1)) - log x + c b (1/x)) = _
  change _ = (1/x)/(1+1/x)-log (1+1/x)+c b ((1/x)/(1+1/x))-c b (1/x)
  rw [hr, ← hl]; ring

private theorem limf (b : Bool) : Tendsto (f b) atTop (𝓝 eulerMascheroniConstant) := by
  have ha := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc := ((dc b 0).continuousAt.tendsto).comp hb
  unfold f
  simpa [Function.comp_def,c] using ha.add hc

theorem gamma_bounds : 0.57721565 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57721568 := by
  have hu : Antitone (f false) := antitone_nat_of_succ_le (fun n => by
    exact sub_nonpos.mp ((diff false n).trans_le (gsign _ (by positivity)).1))
  have hl : Monotone (f true) := monotone_nat_of_le_succ (fun n => by
    apply sub_nonneg.mp; rw [diff]; exact (gsign _ (by positivity)).2)
  have ub := hu.le_of_tendsto (limf false) 63
  have lb := hl.ge_of_tendsto (limf true) 63
  have hr : (4.7438909036 : ℝ) < (harmonic 64 : ℝ) ∧ (harmonic 64 : ℝ) < 4.743890904 := by norm_num [harmonic,Finset.sum_range_succ]
  have hlog : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num, log_pow]; norm_num
  norm_num [f,c] at ub lb
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, hr.1, hr.2]

end GammaCertificate

end GammaInput
end SchoenPart0
section SchoenPart1

open Finset Real Set MeasureTheory
namespace SchoenfeldFinite
noncomputable def T (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range n, u^k / (k.factorial:ℝ)
noncomputable def qterm (u : ℝ) (n : ℕ) := u^(n+1)/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ))
noncomputable def H (n : ℕ) (u : ℝ) := log u + ∑ k ∈ Finset.range n, qterm u k

theorem dH (n : ℕ) (u : ℝ) (hu : 0<u) : HasDerivAt (H n) (T (n+1) u/u) u := by
  induction n with
  | zero =>
    rw [show H 0 = log by funext z; simp [H]]
    simpa [T,one_div] using Real.hasDerivAt_log hu.ne'
  | succ n ih =>
    have ht := (((hasDerivAt_id u).pow (n+1)).div_const (((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))
    convert ih.add ht using 1
    · funext x; simp [H,qterm,Finset.sum_range_succ,add_assoc]
    · simp only [T,Finset.sum_range_succ _ (n+1), id_eq, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h : (0:ℝ)<(n:ℝ)+1 := by positivity
      have hfac : (0:ℝ)<((n+1).factorial:ℝ) := by positivity
      rw [add_div]; field_simp; ring

theorem exp_error (u : ℝ) (hu : 0 ≤ u) (h14 : u ≤ 14) : |exp u - T 65 u| ≤ 1/10^12 := by
  have hx : ‖(u:ℂ)‖ / (65+1:ℕ) ≤ 1/2 := by simp [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hu]; linarith
  have h := Complex.exp_bound' (n:=65) (x:=(u:ℂ)) hx
  have he : ‖(u:ℂ)‖=u := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  rw [he] at h
  have hh : |exp u - T 65 u| ≤ u^65/((Nat.factorial 65):ℝ)*2 := by
    rw [←Real.norm_eq_abs,←Complex.norm_real]
    simpa [T,Complex.ofReal_exp] using h
  have hpower := pow_le_pow_left₀ hu h14 65
  calc
    _ ≤ _ := hh
    _ ≤ (14:ℝ)^65/((Nat.factorial 65):ℝ)*2 := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]
noncomputable def slope (x : ℝ) := T 65 (log x)/(log x)/x

theorem integral_approx (x : ℝ) (hx : 2 ≤ x) (hxM : x≤10^6) :
    |(∫ t in (2:ℝ)..x, 1/log t) - (H 64 (log x)-H 64 (log 2))| ≤ 1/10^6 := by
  have hlogM : log (10^6:ℝ) ≤ 14 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (14:ℝ) = (14:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (10:ℝ)^6 ≤ 2.7182818283^14) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  have ht (t : ℝ) (h : t ∈ uIcc 2 x) : 2 ≤ t ∧ t ≤ x := by simpa [uIcc_of_le hx] using h
  have der (t : ℝ) (h : t∈uIcc 2 x) :
      HasDerivAt (fun y => H 64 (log y)) (slope t) t := by
    have ht' := ht t h
    have h1 : 1<t := by linarith [ht'.1]
    have hn : t≠0 := by linarith
    convert (dH 64 (log t) (log_pos h1)).comp t (Real.hasDerivAt_log hn) using 1 <;> rfl
  have hi : IntervalIntegrable slope volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have ht' := ht t h
    have h0 : t≠0 := by linarith [ht'.1]
    have hl : log t≠0 := (log_pos (by linarith [ht'.1])).ne'
    apply ContinuousAt.continuousWithinAt
    unfold slope T; fun_prop (disch := assumption)
  have hli : IntervalIntegrable (fun t : ℝ => 1/log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t h; have ht' := ht t h
    have h0 : t≠0 := by linarith [ht'.1]
    have hl : log t≠0 := (log_pos (by linarith [ht'.1])).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have hb (t : ℝ) (h : t∈Set.uIoc 2 x) : ‖1/log t - slope t‖ ≤ 1/10^12 := by
    rw [Set.uIoc_of_le hx] at h
    have h1 : 1<t := by linarith [h.1]
    have hlt := Real.log_pos h1
    have h0 : 0<t := by linarith
    have hlow := log_le_log (by norm_num : (0:ℝ)<2) h.1.le
    have hp : 1≤t*log t := by nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_right h.1.le hlt.le]
    have he := exp_error (log t) hlt.le ((log_le_log h0 (h.2.trans hxM)).trans hlogM)
    rw [Real.exp_log h0] at he
    rw [Real.norm_eq_abs,show 1/log t - slope t=(t-T 65 (log t))/(t*log t) by unfold slope;field_simp]
    rw [abs_div,abs_of_pos (mul_pos h0 hlt)]
    exact (div_le_self (abs_nonneg _) hp).trans he
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hli hi, intervalIntegral.integral_eq_sub_of_hasDerivAt der hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)] at hb'
  linarith

theorem small_tail :
    0 ≤ (∑' k, qterm (log 2) k) - (∑ k ∈ Finset.range 64, qterm (log 2) k) ∧
    (∑' k, qterm (log 2) k) - (∑ k ∈ Finset.range 64, qterm (log 2) k) ≤ 1/10^12 := by
  have hu : 0 ≤ log 2 := by positivity
  have hu1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hp (n : ℕ) : 2^n ≤ (n+1).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,Nat.factorial_succ (n+1),Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have hq (n : ℕ) : qterm (log 2) n ≤ ((1:ℝ)/2)^n := by
    unfold qterm
    have hfac : (2:ℝ)^n ≤ ((n+1).factorial:ℝ) := by exact_mod_cast hp n
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [div_pow,one_pow]
    apply div_le_div₀ (by norm_num) (pow_le_one₀ hu hu1) (by positivity)
    exact hfac.trans (le_mul_of_one_le_left (by positivity) hn)
  have hsum := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  have hpos (n : ℕ) : 0≤qterm (log 2) n := by unfold qterm;positivity
  have hs := Summable.of_nonneg_of_le hpos hq hsum
  have split := hs.sum_add_tsum_nat_add 64
  have ht := ((summable_nat_add_iff 64).2 hs).tsum_le_tsum (fun i => hq (i+64)) ((summable_nat_add_iff 64).2 hsum)
  have hzero : 0 ≤ ∑' i, qterm (log 2) (i+64) := tsum_nonneg (fun _ => hpos _)
  simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)] at ht
  norm_num at ht
  constructor <;> linarith

noncomputable def li (x : ℝ) := (∫ t in (2:ℝ)..x, 1/log t) +
  (eulerMascheroniConstant + log (log 2) + ∑' k, qterm (log 2) k)

theorem approx (x : ℝ) (hx : 2≤x) (hM : x≤10^6) :
    |li x - (Real.eulerMascheroniConstant + H 64 (log x))| ≤ 2/10^6 := by
  have hi := abs_le.mp (integral_approx x hx hM)
  have h2 := small_tail
  rw [show H 64 (log 2) = log (log 2) + ∑ k ∈ Finset.range 64, qterm (log 2) k by rfl] at hi
  unfold li
  apply abs_le.mpr
  constructor <;> linarith [h2.1,h2.2,hi.1,hi.2]


theorem node_bounds (x lo hi : ℝ) (hx : 2≤x) (hM : x≤10^6)
    (hlo : lo ≤ H 64 (log x)) (hhi : H 64 (log x) ≤ hi)
    (hg : 0.57721565 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57721568) :
    lo + 0.577213 ≤ li x ∧ li x ≤ hi + 0.577218 := by
  have h := abs_le.mp (approx x hx hM)
  constructor <;> linarith [h.1,h.2,hg.1,hg.2]

end SchoenfeldFinite

end SchoenPart1
section SchoenPart2

namespace SchoenNode
open Finset Real
abbrev D : ℕ := 10^22
namespace Low
private def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => let b := sq n a; b*b/D
def ex (a : ℕ) : ℕ := sq 36 (D + a / 68719476736)
private theorem scaled_div (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ) : ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b
private theorem sq_le (n a : ℕ) (t : ℝ) (h : (a:ℝ)/D ≤ Real.exp t) :
    ((sq n a : ℕ):ℝ)/D ≤ Real.exp ((2:ℝ)^n*t) := by
  induction n with
  | zero => simpa [sq] using h
  | succ n ih =>
    simp only [sq]
    have hu := scaled_div (sq n a * sq n a) D (by decide)
    push_cast at hu
    have hp := mul_self_le_mul_self (by positivity : 0 ≤ ((sq n a:ℕ):ℝ)/D) ih
    rw [← Real.exp_add] at hp
    rw [show (2:ℝ)^(n+1)*t = 2^n*t + 2^n*t by ring]
    refine le_trans ?_ hp
    norm_num [D] at hu ⊢
    linarith
theorem ex_le (a : ℕ) : ((ex a:ℕ):ℝ)/D ≤ Real.exp ((a:ℝ)/D) := by
  have hu := scaled_div a 68719476736 (by decide)
  have hl := Real.add_one_le_exp ((a:ℝ)/D/68719476736)
  have h : ((D+a/68719476736:ℕ):ℝ)/D ≤ Real.exp ((a:ℝ)/D/68719476736) := by
    push_cast
    norm_num [D] at *
    linarith
  have h' := sq_le 36 _ _ h
  convert h' using 2 <;> norm_num [ex,D] <;> ring
end Low
namespace High
abbrev K : ℕ := 68719476736
private def up (a b : ℕ) := a / b + 1

private theorem up_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/b)) hb).le

private def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => let b := sq k a; up (b*b) D
def ex (a : ℕ) := sq 36 (up (D*D*K) (D*K-a))

private theorem sq_ge (k a : ℕ) (t : ℝ) (h : Real.exp t ≤ (a:ℝ)/D) :
    Real.exp ((2:ℝ)^k*t) ≤ (sq k a : ℝ)/D := by
  induction k with
  | zero => simpa [sq] using h
  | succ k ih =>
    rw [show (2:ℝ)^(k+1)*t=2^k*t+2^k*t by ring, Real.exp_add]
    apply (mul_self_le_mul_self (Real.exp_pos _).le ih).trans
    have hh := up_ge (sq k a * sq k a) D (by decide)
    push_cast at hh
    change _ ≤ (up (sq k a * sq k a) D : ℝ)/D
    norm_num [D] at hh ⊢
    linarith

theorem ex_ge (a : ℕ) (ha : a < D*K) : Real.exp ((a:ℝ)/D) ≤ (ex a : ℝ)/D := by
  have hpos : 0 < D*K-a := by omega
  have hk : (a:ℝ) < (D:ℝ)*K := by exact_mod_cast ha
  have hh := up_ge (D*D*K) (D*K-a) hpos
  rw [Nat.cast_sub ha.le] at hh
  push_cast at hh
  have hfrac : (a:ℝ)/D/K < 1 := by
    apply (div_lt_iff₀ (by norm_num [K])).mpr
    apply (div_lt_iff₀ (by norm_num [D])).mpr
    simpa [mul_comm] using hk
  have ht := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ (a:ℝ)/D/K) hfrac
  have h1 : Real.exp ((a:ℝ)/D/K) ≤ (up (D*D*K) (D*K-a) : ℝ)/D := by
    refine ht.trans ?_
    calc 1/(1-(a:ℝ)/D/K) = (((D:ℝ)*D*K)/((D:ℝ)*K-a))/D := by
           field_simp
           <;> ring
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [D,K] at hh ⊢; exact hh) (by norm_num [D])
  have h2 := sq_ge 36 _ _ h1
  convert h2 using 2 <;> norm_num [K,ex] <;> ring

end High
def term (a n : ℕ) := a^(n+1) / (D^n*((n+1)*(n+1).factorial))
def poly (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => poly a n + term a n
private theorem poly_bounds (a n : ℕ) :
    ((poly a n:ℕ):ℝ)/D ≤ ∑ k ∈ range n, SchoenfeldFinite.qterm ((a:ℝ)/D) k ∧
    (∑ k ∈ range n, SchoenfeldFinite.qterm ((a:ℝ)/D) k) ≤ ((poly a n:ℕ):ℝ)/D+n/D := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    let b := D^n*((n+1)*(n+1).factorial)
    have hb : 0 < b := by dsimp [b]; positivity
    have hl : ((a^(n+1)/b:ℕ):ℝ) ≤ (a:ℝ)^(n+1)/b := by
      apply (le_div_iff₀ (by exact_mod_cast hb)).2
      exact_mod_cast Nat.div_mul_le_self (a^(n+1)) b
    have hu : (a:ℝ)^(n+1)/b ≤ ((a^(n+1)/b:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hb)).2
      exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a^(n+1)/b)) hb).le
    have he : SchoenfeldFinite.qterm ((a:ℝ)/D) n = ((a:ℝ)^(n+1)/b)/D := by
      dsimp [SchoenfeldFinite.qterm,b]
      push_cast
      rw [div_pow,pow_succ (10^22:ℝ)]
      simp only [div_div]; congr 1 <;> ring
    rw [Finset.sum_range_succ,he]
    simp only [poly,term,Nat.cast_add,Nat.cast_succ,add_div]
    change (↑(poly a n) / (D:ℝ) + ↑(a^(n+1)/b) / D ≤ _ ∧ _ ≤ _)
    dsimp only [b] at hl hu ⊢; norm_num [D] at *; constructor <;> linarith

private theorem monotone_sum (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    (∑ k ∈ range n, SchoenfeldFinite.qterm u k) ≤ ∑ k ∈ range n, SchoenfeldFinite.qterm v k := by
  apply sum_le_sum
  intro k hk
  unfold SchoenfeldFinite.qterm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu h _) (by positivity)

theorem log_bounds (n a b : ℕ) (hn : 0 < n) (ha : High.ex a ≤ n*D) (hb : n*D ≤ Low.ex b) (hcap : a < D*High.K) :
    (a:ℝ)/D ≤ Real.log n ∧ Real.log n ≤ (b:ℝ)/D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (Real.le_log_iff_exp_le hn').mpr
    refine (High.ex_ge a hcap).trans ((div_le_iff₀ (by norm_num [D])).mpr ?_)
    exact_mod_cast ha
  · apply (Real.log_le_iff_le_exp hn').mpr
    refine le_trans ((le_div_iff₀ (by norm_num [D])).mpr ?_) (Low.ex_le b)
    exact_mod_cast hb

theorem node (n a b c e : ℕ) (hn : 0<n) (hc0 : 0<a)
    (ha : High.ex a ≤ n*D) (hb : n*D ≤ Low.ex b) (hcap : a < D*High.K)
    (hc : High.ex c ≤ a) (he : b ≤ Low.ex e) (hcapc : c < D*High.K) :
    ((c+poly a 64 : ℕ):ℝ)/D ≤ SchoenfeldFinite.H 64 (Real.log n) ∧
    SchoenfeldFinite.H 64 (Real.log n) ≤ ((e+poly b 64+64 : ℕ):ℝ)/D := by
  obtain ⟨hl,hu⟩ := log_bounds n a b hn ha hb hcap
  have hz := lt_of_lt_of_le (show 0 < (a:ℝ)/D by positivity) hl
  have hv : (c:ℝ)/D ≤ Real.log (Real.log n) := by
    apply (Real.le_log_iff_exp_le hz).mpr
    exact (High.ex_ge c hcapc).trans ((div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num [D])).trans hl)
  have hw : Real.log (Real.log n) ≤ (e:ℝ)/D := by
    apply (Real.log_le_iff_le_exp hz).mpr
    exact hu.trans ((div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num [D])).trans (Low.ex_le e))
  have hp := (poly_bounds a 64).1.trans (monotone_sum 64 (by positivity) hl)
  have hq := (monotone_sum 64 hz.le hu).trans (poly_bounds b 64).2
  unfold SchoenfeldFinite.H
  push_cast
  constructor <;> linarith
end SchoenNode
namespace SchoenNode
def Cert (n l u g : ℕ) : Prop :=
  (g:ℝ)/10000 ≤ Real.log n ∧
  (l:ℝ)/64 ≤ SchoenfeldFinite.H 64 (Real.log n)+0.5772-0.000002 ∧
  SchoenfeldFinite.H 64 (Real.log n)+0.5773+0.000002 ≤ (u:ℝ)/64

theorem certify (n a b c e l u g : ℕ)
    (check : 0 < n ∧ 0 < a ∧ High.ex a ≤ n*D ∧ n*D ≤ Low.ex b ∧ a < D*High.K ∧
      High.ex c ≤ a ∧ b ≤ Low.ex e ∧ c < D*High.K ∧ g*D ≤ a*10000 ∧
      l*D ≤ 64*(c+poly a 64+577198*(D/1000000)) ∧
      64*(e+poly b 64+64+577302*(D/1000000)) ≤ u*D) : Cert n l u g := by
  obtain ⟨hn,ha0,ha,hb,cap,hc,he,capc,hg,hl,hu⟩ := check
  have hx := (log_bounds n a b hn ha hb cap).1
  obtain ⟨hs,ht⟩ := node n a b c e hn ha0 ha hb cap hc he capc
  have g' : (g:ℝ)*D ≤ (a:ℝ)*10000 := by exact_mod_cast hg
  have l' : (l:ℝ)*D ≤ 64*((c:ℝ)+(poly a 64:ℝ)+577198*10000000000000000) := by exact_mod_cast hl
  have u' : 64*((e:ℝ)+(poly b 64:ℝ)+64+577302*10000000000000000) ≤ (u:ℝ)*D := by exact_mod_cast hu
  unfold Cert
  push_cast at hs ht
  norm_num [D] at hx hs ht g' l' u'
  exact ⟨by linarith,by linarith,by linarith⟩
end SchoenNode

end SchoenPart2

section SchoenPart4

open Finset Real Set MeasureTheory
namespace SchoenfeldBridge
def primeCount (n : ℕ) := ((Finset.range (n+1)).filter Nat.Prime).card
theorem primeCount_mono : Monotone primeCount := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
noncomputable def liC (C x : ℝ) := (∫ t in (2:ℝ)..x, 1/Real.log t) + C
noncomputable def budget (x : ℝ) := Real.sqrt x * Real.log x / (8*Real.pi)
def Closed (C : ℝ) (i j : ℕ) : Prop :=
  ∀ x : ℝ, (i:ℝ) ≤ x → x ≤ (j:ℝ) → |(primeCount ⌊x⌋₊ : ℝ) - liC C x| ≤ budget x
theorem join {C : ℝ} {i j k : ℕ} (a : Closed C i j) (b : Closed C j k) : Closed C i k := by
  intro x hi hk
  by_cases hj : x ≤ j
  · exact a x hi hj
  · exact b x (le_of_not_ge hj) hk
private theorem intLog {a b : ℝ} (ha : 2≤a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => 1/log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hab] at ht
  have hp : 1<t := by linarith [ht.1]
  have ht0 : t≠0 := by linarith
  have hl : log t ≠ 0 := (log_pos hp).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)
theorem liC_mono {C a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : liC C a ≤ liC C b := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (intLog (le_refl 2) ha) (intLog ha hab)
  have hp : 0 ≤ ∫ t in a..b, 1/log t :=
    intervalIntegral.integral_nonneg hab (fun t ht => by have h := log_pos (by linarith [ht.1] : 1<t); positivity)
  unfold liC
  linarith
theorem budget_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : budget a ≤ budget b := by
  unfold budget
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (Real.sqrt_le_sqrt hab) (Real.log_le_log (by linarith) hab)
    (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
theorem closedCell {i j : ℕ} {C lo hi el : ℝ} (h2 : 2 ≤ i)
    (hlo : lo ≤ liC C i) (hhi : liC C j ≤ hi) (hp : (primeCount j:ℝ)-lo ≤ el)
    (hm : hi-(primeCount i:ℝ) ≤ el) (he : el ≤ budget i) : Closed C i j := by
  intro x hix hxj
  have h2i : (2:ℝ) ≤ i := by exact_mod_cast h2
  have h1 : i ≤ ⌊x⌋₊ := Nat.le_floor hix
  have h2' : ⌊x⌋₊ ≤ j := Nat.floor_le_of_le hxj
  have hp1 : (primeCount i:ℝ) ≤ primeCount ⌊x⌋₊ := by exact_mod_cast primeCount_mono h1
  have hp2 : (primeCount ⌊x⌋₊:ℝ) ≤ primeCount j := by exact_mod_cast primeCount_mono h2'
  have l := hlo.trans (liC_mono h2i hix)
  have u := (liC_mono (h2i.trans hix) hxj).trans hhi
  have b := he.trans (budget_mono h2i hix)
  apply abs_le.mpr
  constructor <;> linarith

private def freeOf (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => freeOf p k && decide (p % (k+2) ≠ 0)
private theorem freeOf_spec (p k : ℕ) : freeOf p k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
  induction k with
  | zero => simp [freeOf]; omega
  | succ k ih =>
    simp only [freeOf, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨h1,h2⟩ d hd hu
      by_cases h : d = k+2
      · subst d; exact fun hh => h2 (Nat.mod_eq_zero_of_dvd hh)
      · exact h1 d hd (by omega)
    · intro h
      exact ⟨fun d hd hu => h d hd (by omega), fun hh => h _ (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hh)⟩
def fastPrime (p : ℕ) : Bool := if p < 1733 then decide (2 ≤ p) && freeOf p (min (p-2) 40) else decide (Nat.Prime p)
theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ Nat.Prime p := by
  unfold fastPrime
  split_ifs with hsmall
  · rw [Bool.and_eq_true,decide_eq_true_eq,freeOf_spec]
    constructor
    · rintro ⟨hp,h⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun d hd hsq => h d hd ?_⟩
      have hlt : p.sqrt < 42 := Nat.sqrt_lt.mpr (by omega)
      have hsp : p.sqrt < p := Nat.sqrt_lt_self (by omega)
      omega
    · intro hp
      refine ⟨hp.two_le, fun d hd hu hh => ?_⟩
      have := (Nat.dvd_prime hp).mp hh
      omega
  · simp

private def bases : List ℕ := (List.range 1001).filter fastPrime
private def W : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W_eq : W = bases.prod := by decide +kernel
private theorem mem_bases {p : ℕ} : p ∈ bases ↔ p ≤ 1000 ∧ Nat.Prime p := by
  simp [bases,List.mem_filter,fastPrime_iff]; omega
private theorem dvdW {p : ℕ} (hp : Nat.Prime p) (h : p ≤ 1000) : p ∣ W := by
  rw [W_eq]
  exact List.dvd_prod (mem_bases.mpr ⟨h,hp⟩)
private def test (p : ℕ) : Bool := if p ≤ 1000 then fastPrime p else decide (p.gcd W = 1)
private theorem test_iff (p : ℕ) (hu : p ≤ 1000000) : test p = true ↔ Nat.Prime p := by
  unfold test
  split_ifs with h
  · exact fastPrime_iff _
  rw [decide_eq_true_eq]
  change Nat.Coprime p W ↔ p.Prime
  constructor
  · intro hcop
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun m hm hsq hdiv => ?_⟩
    have hsmall : p.sqrt < 1001 := Nat.sqrt_lt.mpr (by omega)
    have ht := Nat.minFac_prime (by omega : m ≠ 1)
    have hW := dvdW ht ((Nat.minFac_le (by omega)).trans (show m≤1000 by omega))
    have hb := Nat.dvd_gcd ((Nat.minFac_dvd m).trans hdiv) hW
    rw [hcop.gcd_eq_one,Nat.dvd_one] at hb
    have := ht.two_le
    omega
  · intro hp
    rw [W_eq,Nat.coprime_list_prod_right_iff]
    intro a ha
    obtain ⟨ha1,hap⟩ := mem_bases.mp ha
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hap.pos (by omega))
def countDiff (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countDiff a k + (if test (a+k+1) then 1 else 0)
theorem count_add (a k : ℕ) (h : a+k ≤ 1000000) :
    primeCount (a+k) = primeCount a + countDiff a k := by
  induction k with
  | zero => simp [countDiff]
  | succ k ih =>
    have hs (n : ℕ) : primeCount (n+1) = primeCount n + (if n.succ.Prime then 1 else 0) := by
      unfold primeCount
      rw [Finset.range_add_one,Finset.filter_insert]
      split_ifs <;> simp [Finset.mem_filter]
    rw [← Nat.add_assoc,hs,ih (by omega)]
    simp [countDiff,test_iff _ h,Nat.add_assoc]

end SchoenfeldBridge
end SchoenPart4
section SchoenPart5
namespace SchoenAssemble
open Real SchoenfeldBridge
noncomputable def constant := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k, SchoenfeldFinite.qterm (Real.log 2) k

theorem certLi {n l u g : ℕ} (h2 : 2≤n) (hm : n≤1000000) (h : SchoenNode.Cert n l u g) :
    (l:ℝ)/64 ≤ liC constant n ∧ liC constant n ≤ (u:ℝ)/64 := by
  have hn : (2:ℝ)≤n := by exact_mod_cast h2
  have hx : (n:ℝ)≤10^6 := by norm_num;exact_mod_cast hm
  have hz := abs_le.mp (SchoenfeldFinite.approx n hn hx)
  have hg := GammaCertificate.gamma_bounds
  change (l:ℝ)/64 ≤ SchoenfeldFinite.li n ∧ SchoenfeldFinite.li n ≤ (u:ℝ)/64
  constructor <;> linarith [h.2.1,h.2.2,hz.1,hz.2,hg.1,hg.2]

theorem cell (a b la ua ga lb ub gb ca cb B q : ℕ)
    (na : SchoenNode.Cert a la ua ga) (nb : SchoenNode.Cert b lb ub gb)
    (pa : primeCount a = ca) (pb : primeCount b = cb)
    (h : 2≤a ∧ a≤b ∧ b≤1000000 ∧ q*q≤10000*a ∧ B*176*100*10000 ≤ 64*7*q*ga ∧
         64*cb≤B+la ∧ ub≤B+64*ca) : Closed constant a b := by
  obtain ⟨ha,hab,hm,hq,hg,hp,hn⟩ := h
  have hpi : (8*Real.pi:ℝ) ≤ 176/7 := by linarith [Real.pi_lt_d4]
  have hnow : (q:ℝ)/100 ≤ Real.sqrt a := by
    apply Real.le_sqrt_of_sq_le
    have hh : (q:ℝ)*q ≤ 10000*a := by exact_mod_cast hq
    nlinarith only [hh]
  have hlog := na.1
  have he : (B:ℝ)/64 ≤ budget a := by
    unfold budget
    apply (le_div_iff₀ (by positivity)).2
    have hag : (B:ℝ)*176*100*10000 ≤ 64*7*q*ga := by exact_mod_cast hg
    calc
      (B:ℝ)/64*(8*Real.pi) ≤ (B:ℝ)/64*(176/7) := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ ≤ ((q:ℝ)/100)*((ga:ℝ)/10000) := by linarith only [hag]
      _ ≤ _ := mul_le_mul hnow hlog (by positivity) (Real.sqrt_nonneg _)
  apply closedCell (lo:=(la:ℝ)/64) (hi:=(ub:ℝ)/64) (el:=(B:ℝ)/64) ha
    (certLi ha (hab.trans hm) na).1 (certLi (ha.trans hab) hm nb).2 _ _ he
  · rw [pb]; have hh : 64*(cb:ℝ)≤B+la := by exact_mod_cast hp
    linarith
  · rw [pa]; have hh : (ub:ℝ)≤B+64*ca := by exact_mod_cast hn
    linarith
end SchoenAssemble


end SchoenPart5
namespace SchoenAssemble
open SchoenfeldBridge

open SchoenNode
private def Step (a b ca cb : ℕ) := primeCount a = ca → primeCount b = cb ∧ Closed constant a b
private theorem chain {a b c ca cb cc : ℕ} (h : Step a b ca cb) (h' : Step b c cb cc) :
    Step a c ca cc := by
  intro x
  obtain ⟨hb,h1⟩ := h x
  obtain ⟨hc,h2⟩ := h' hb
  exact ⟨hc,SchoenfeldBridge.join h1 h2⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem initial : primeCount 2657 = 384 := by
  have pi0 : primeCount 0 = 0 := by decide
  have pi1024 : primeCount 1024 = 172 := by
    have hd : countDiff 0 1024 = 172 := by decide +kernel
    exact (count_add 0 1024 (by decide)).trans (by rw [pi0,hd])
  have pi2048 : primeCount 2048 = 309 := by
    have hd : countDiff 1024 1024 = 137 := by decide +kernel
    exact (count_add 1024 1024 (by decide)).trans (by rw [pi1024,hd])
  have pi2657 : primeCount 2657 = 384 := by
    have hd : countDiff 2048 609 = 75 := by decide +kernel
    exact (count_add 2048 609 (by decide)).trans (by rw [pi2048,hd])
  exact pi2657
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step2657 : Step 2657 3621 384 506 := by
  intro pi2657
  have pi2661 : primeCount 2661 = 385 := by
    have hd : countDiff 2657 4 = 1 := by decide +kernel
    exact (count_add 2657 4 (by decide)).trans (by rw [pi2657,hd])
  have pi2669 : primeCount 2669 = 386 := by
    have hd : countDiff 2661 8 = 1 := by decide +kernel
    exact (count_add 2661 8 (by decide)).trans (by rw [pi2661,hd])
  have pi2677 : primeCount 2677 = 388 := by
    have hd : countDiff 2669 8 = 2 := by decide +kernel
    exact (count_add 2669 8 (by decide)).trans (by rw [pi2669,hd])
  have pi2693 : primeCount 2693 = 392 := by
    have hd : countDiff 2677 16 = 4 := by decide +kernel
    exact (count_add 2677 16 (by decide)).trans (by rw [pi2677,hd])
  have pi2725 : primeCount 2725 = 397 := by
    have hd : countDiff 2693 32 = 5 := by decide +kernel
    exact (count_add 2693 32 (by decide)).trans (by rw [pi2693,hd])
  have pi2766 : primeCount 2766 = 402 := by
    have hd : countDiff 2725 41 = 5 := by decide +kernel
    exact (count_add 2725 41 (by decide)).trans (by rw [pi2725,hd])
  have pi2806 : primeCount 2806 = 409 := by
    have hd : countDiff 2766 40 = 7 := by decide +kernel
    exact (count_add 2766 40 (by decide)).trans (by rw [pi2766,hd])
  have pi2863 : primeCount 2863 = 416 := by
    have hd : countDiff 2806 57 = 7 := by decide +kernel
    exact (count_add 2806 57 (by decide)).trans (by rw [pi2806,hd])
  have pi2921 : primeCount 2921 = 422 := by
    have hd : countDiff 2863 58 = 6 := by decide +kernel
    exact (count_add 2863 58 (by decide)).trans (by rw [pi2863,hd])
  have pi2970 : primeCount 2970 = 428 := by
    have hd : countDiff 2921 49 = 6 := by decide +kernel
    exact (count_add 2921 49 (by decide)).trans (by rw [pi2921,hd])
  have pi3020 : primeCount 3020 = 433 := by
    have hd : countDiff 2970 50 = 5 := by decide +kernel
    exact (count_add 2970 50 (by decide)).trans (by rw [pi2970,hd])
  have pi3061 : primeCount 3061 = 438 := by
    have hd : countDiff 3020 41 = 5 := by decide +kernel
    exact (count_add 3020 41 (by decide)).trans (by rw [pi3020,hd])
  have pi3103 : primeCount 3103 = 442 := by
    have hd : countDiff 3061 42 = 4 := by decide +kernel
    exact (count_add 3061 42 (by decide)).trans (by rw [pi3061,hd])
  have pi3136 : primeCount 3136 = 445 := by
    have hd : countDiff 3103 33 = 3 := by decide +kernel
    exact (count_add 3103 33 (by decide)).trans (by rw [pi3103,hd])
  have pi3161 : primeCount 3161 = 446 := by
    have hd : countDiff 3136 25 = 1 := by decide +kernel
    exact (count_add 3136 25 (by decide)).trans (by rw [pi3136,hd])
  have pi3170 : primeCount 3170 = 449 := by
    have hd : countDiff 3161 9 = 3 := by decide +kernel
    exact (count_add 3161 9 (by decide)).trans (by rw [pi3161,hd])
  have pi3195 : primeCount 3195 = 452 := by
    have hd : countDiff 3170 25 = 3 := by decide +kernel
    exact (count_add 3170 25 (by decide)).trans (by rw [pi3170,hd])
  have pi3219 : primeCount 3219 = 455 := by
    have hd : countDiff 3195 24 = 3 := by decide +kernel
    exact (count_add 3195 24 (by decide)).trans (by rw [pi3195,hd])
  have pi3244 : primeCount 3244 = 457 := by
    have hd : countDiff 3219 25 = 2 := by decide +kernel
    exact (count_add 3219 25 (by decide)).trans (by rw [pi3219,hd])
  have pi3261 : primeCount 3261 = 461 := by
    have hd : countDiff 3244 17 = 4 := by decide +kernel
    exact (count_add 3244 17 (by decide)).trans (by rw [pi3244,hd])
  have pi3294 : primeCount 3294 = 462 := by
    have hd : countDiff 3261 33 = 1 := by decide +kernel
    exact (count_add 3261 33 (by decide)).trans (by rw [pi3261,hd])
  have pi3303 : primeCount 3303 = 464 := by
    have hd : countDiff 3294 9 = 2 := by decide +kernel
    exact (count_add 3294 9 (by decide)).trans (by rw [pi3294,hd])
  have pi3320 : primeCount 3320 = 467 := by
    have hd : countDiff 3303 17 = 3 := by decide +kernel
    exact (count_add 3303 17 (by decide)).trans (by rw [pi3303,hd])
  have pi3344 : primeCount 3344 = 471 := by
    have hd : countDiff 3320 24 = 4 := by decide +kernel
    exact (count_add 3320 24 (by decide)).trans (by rw [pi3320,hd])
  have pi3378 : primeCount 3378 = 476 := by
    have hd : countDiff 3344 34 = 5 := by decide +kernel
    exact (count_add 3344 34 (by decide)).trans (by rw [pi3344,hd])
  have pi3419 : primeCount 3419 = 480 := by
    have hd : countDiff 3378 41 = 4 := by decide +kernel
    exact (count_add 3378 41 (by decide)).trans (by rw [pi3378,hd])
  have pi3453 : primeCount 3453 = 482 := by
    have hd : countDiff 3419 34 = 2 := by decide +kernel
    exact (count_add 3419 34 (by decide)).trans (by rw [pi3419,hd])
  have pi3470 : primeCount 3470 = 487 := by
    have hd : countDiff 3453 17 = 5 := by decide +kernel
    exact (count_add 3453 17 (by decide)).trans (by rw [pi3453,hd])
  have pi3512 : primeCount 3512 = 490 := by
    have hd : countDiff 3470 42 = 3 := by decide +kernel
    exact (count_add 3470 42 (by decide)).trans (by rw [pi3470,hd])
  have pi3537 : primeCount 3537 = 494 := by
    have hd : countDiff 3512 25 = 4 := by decide +kernel
    exact (count_add 3512 25 (by decide)).trans (by rw [pi3512,hd])
  have pi3571 : primeCount 3571 = 500 := by
    have hd : countDiff 3537 34 = 6 := by decide +kernel
    exact (count_add 3537 34 (by decide)).trans (by rw [pi3537,hd])
  have pi3621 : primeCount 3621 = 506 := by
    have hd : countDiff 3571 50 = 6 := by decide +kernel
    exact (count_add 3571 50 (by decide)).trans (by rw [pi3571,hd])
  have n2657 : Cert 2657 25573 25575 78849 := certify 2657 78849529410000000000000 78849529500000000000000 20649562480000000000000 20649562580000000000000 25573 25575 78849 (by decide +kernel)
  have n2661 : Cert 2661 25605 25608 78864 := certify 2661 78864572660000000000000 78864572750000000000000 20651470140000000000000 20651470240000000000000 25605 25608 78864 (by decide +kernel)
  have n2669 : Cert 2669 25670 25673 78894 := certify 2669 78894591450000000000000 78894591540000000000000 20655275790000000000000 20655275890000000000000 25670 25673 78894 (by decide +kernel)
  have n2677 : Cert 2677 25735 25738 78924 := certify 2677 78924520390000000000000 78924520480000000000000 20659068600000000000000 20659068700000000000000 25735 25738 78924 (by decide +kernel)
  have n2693 : Cert 2693 25865 25868 78984 := certify 2693 78984110880000000000000 78984110970000000000000 20666616070000000000000 20666616170000000000000 25865 25868 78984 (by decide +kernel)
  have n2725 : Cert 2725 26124 26127 79102 := certify 2725 79102237030000000000000 79102237120000000000000 20681560580000000000000 20681560680000000000000 26124 26127 79102 (by decide +kernel)
  have n2766 : Cert 2766 26455 26458 79251 := certify 2766 79251575080000000000000 79251575170000000000000 20700421900000000000000 20700422000000000000000 26455 26458 79251 (by decide +kernel)
  have n2806 : Cert 2806 26778 26781 79395 := certify 2806 79395152560000000000000 79395152650000000000000 20718522180000000000000 20718522280000000000000 26778 26781 79395 (by decide +kernel)
  have n2863 : Cert 2863 27237 27240 79596 := certify 2863 79596253010000000000000 79596253100000000000000 20743819220000000000000 20743819320000000000000 27237 27240 79596 (by decide +kernel)
  have n2921 : Cert 2921 27703 27706 79796 := certify 2921 79796812980000000000000 79796813070000000000000 20768984690000000000000 20768984790000000000000 27703 27706 79796 (by decide +kernel)
  have n2970 : Cert 2970 28095 28098 79963 := certify 2970 79963172270000000000000 79963172360000000000000 20789810850000000000000 20789810950000000000000 28095 28098 79963 (by decide +kernel)
  have n3020 : Cert 3020 28495 28498 80130 := certify 3020 80130121060000000000000 80130121150000000000000 20810667290000000000000 20810667390000000000000 28495 28498 80130 (by decide +kernel)
  have n3061 : Cert 3061 28822 28825 80264 := certify 3061 80264969340000000000000 80264969430000000000000 20827481810000000000000 20827481910000000000000 28822 28825 80264 (by decide +kernel)
  have n3103 : Cert 3103 29157 29160 80401 := certify 3103 80401246600000000000000 80401246690000000000000 20844445840000000000000 20844445940000000000000 29157 29160 80401 (by decide +kernel)
  have n3136 : Cert 3136 29419 29422 80507 := certify 3136 80507033770000000000000 80507033860000000000000 20857594590000000000000 20857594690000000000000 29419 29422 80507 (by decide +kernel)
  have n3161 : Cert 3161 29618 29621 80586 := certify 3161 80586437080000000000000 80586437170000000000000 20867452630000000000000 20867452740000000000000 29618 29621 80586 (by decide +kernel)
  have n3170 : Cert 3170 29689 29692 80614 := certify 3170 80614868620000000000000 80614868710000000000000 20870980090000000000000 20870980190000000000000 29689 29692 80614 (by decide +kernel)
  have n3195 : Cert 3195 29888 29891 80693 := certify 3195 80693423620000000000000 80693423710000000000000 20880719830000000000000 20880719930000000000000 29888 29891 80693 (by decide +kernel)
  have n3219 : Cert 3219 30078 30081 80768 := certify 3219 80768260270000000000000 80768260360000000000000 20889989720000000000000 20889989830000000000000 30078 30081 80768 (by decide +kernel)
  have n3244 : Cert 3244 30276 30279 80845 := certify 3244 80845624110000000000000 80845624200000000000000 20899563640000000000000 20899563740000000000000 30276 30279 80845 (by decide +kernel)
  have n3261 : Cert 3261 30410 30413 80897 := certify 3261 80897891710000000000000 80897891800000000000000 20906026660000000000000 20906026760000000000000 30410 30413 80897 (by decide +kernel)
  have n3294 : Cert 3294 30671 30674 80998 := certify 3294 80998579060000000000000 80998579150000000000000 20918465150000000000000 20918465250000000000000 30671 30674 80998 (by decide +kernel)
  have n3303 : Cert 3303 30742 30745 81025 := certify 3303 81025864210000000000000 81025864300000000000000 20921833170000000000000 20921833280000000000000 30742 30745 81025 (by decide +kernel)
  have n3320 : Cert 3320 30877 30880 81077 := certify 3320 81077200570000000000000 81077200660000000000000 20928166970000000000000 20928167070000000000000 30877 30880 81077 (by decide +kernel)
  have n3344 : Cert 3344 31066 31069 81149 := certify 3344 81149229700000000000000 81149229790000000000000 20937047040000000000000 20937047140000000000000 31066 31069 81149 (by decide +kernel)
  have n3378 : Cert 3378 31334 31337 81250 := certify 3378 81250390930000000000000 81250391020000000000000 20949505350000000000000 20949505450000000000000 31334 31337 81250 (by decide +kernel)
  have n3419 : Cert 3419 31657 31660 81371 := certify 3419 81371033850000000000000 81371033940000000000000 20964342630000000000000 20964342730000000000000 31657 31660 81371 (by decide +kernel)
  have n3453 : Cert 3453 31924 31927 81469 := certify 3453 81469986930000000000000 81469987020000000000000 20976495960000000000000 20976496070000000000000 31924 31927 81469 (by decide +kernel)
  have n3470 : Cert 3470 32058 32061 81519 := certify 3470 81519098680000000000000 81519098770000000000000 20982522350000000000000 20982522450000000000000 32058 32061 81519 (by decide +kernel)
  have n3512 : Cert 3512 32387 32390 81639 := certify 3512 81639409500000000000000 81639409590000000000000 20997270070000000000000 20997270180000000000000 32387 32390 81639 (by decide +kernel)
  have n3537 : Cert 3537 32583 32586 81710 := certify 3537 81710341850000000000000 81710341940000000000000 21005954800000000000000 21005954900000000000000 32583 32586 81710 (by decide +kernel)
  have n3571 : Cert 3571 32849 32852 81806 := certify 3571 81806009430000000000000 81806009520000000000000 21017656080000000000000 21017656180000000000000 32849 32852 81806 (by decide +kernel)
  have n3621 : Cert 3621 33240 33243 81945 := certify 3621 81945055050000000000000 81945055140000000000000 21034638650000000000000 21034638750000000000000 33240 33243 81945 (by decide +kernel)
  have c2657 : Closed constant 2657 2661 := cell 2657 2661 25573 25575 78849 25605 25608 78864 384 385 1034 5154 n2657 n2661 pi2657 pi2661 (by decide)
  have c2661 : Closed constant 2661 2669 := cell 2661 2669 25605 25608 78864 25670 25673 78894 385 386 1035 5158 n2661 n2669 pi2661 pi2669 (by decide)
  have c2669 : Closed constant 2669 2677 := cell 2669 2677 25670 25673 78894 25735 25738 78924 386 388 1037 5166 n2669 n2677 pi2669 pi2677 (by decide)
  have c2677 : Closed constant 2677 2693 := cell 2677 2693 25735 25738 78924 25865 25868 78984 388 392 1039 5173 n2677 n2693 pi2677 pi2693 (by decide)
  have c2693 : Closed constant 2693 2725 := cell 2693 2725 25865 25868 78984 26124 26127 79102 392 397 1043 5189 n2693 n2725 pi2693 pi2725 (by decide)
  have c2725 : Closed constant 2725 2766 := cell 2725 2766 26124 26127 79102 26455 26458 79251 397 402 1051 5220 n2725 n2766 pi2725 pi2766 (by decide)
  have c2766 : Closed constant 2766 2806 := cell 2766 2806 26455 26458 79251 26778 26781 79395 402 409 1060 5259 n2766 n2806 pi2766 pi2806 (by decide)
  have c2806 : Closed constant 2806 2863 := cell 2806 2863 26778 26781 79395 27237 27240 79596 409 416 1070 5297 n2806 n2863 pi2806 pi2863 (by decide)
  have c2863 : Closed constant 2863 2921 := cell 2863 2921 27237 27240 79596 27703 27706 79796 416 422 1083 5350 n2863 n2921 pi2863 pi2921 (by decide)
  have c2921 : Closed constant 2921 2970 := cell 2921 2970 27703 27706 79796 28095 28098 79963 422 428 1097 5404 n2921 n2970 pi2921 pi2970 (by decide)
  have c2970 : Closed constant 2970 3020 := cell 2970 3020 28095 28098 79963 28495 28498 80130 428 433 1109 5449 n2970 n3020 pi2970 pi3020 (by decide)
  have c3020 : Closed constant 3020 3061 := cell 3020 3061 28495 28498 80130 28822 28825 80264 433 438 1120 5495 n3020 n3061 pi3020 pi3061 (by decide)
  have c3061 : Closed constant 3061 3103 := cell 3061 3103 28822 28825 80264 29157 29160 80401 438 442 1130 5532 n3061 n3103 pi3061 pi3103 (by decide)
  have c3103 : Closed constant 3103 3136 := cell 3103 3136 29157 29160 80401 29419 29422 80507 442 445 1139 5570 n3103 n3136 pi3103 pi3136 (by decide)
  have c3136 : Closed constant 3136 3161 := cell 3136 3161 29419 29422 80507 29618 29621 80586 445 446 1147 5600 n3136 n3161 pi3136 pi3161 (by decide)
  have c3161 : Closed constant 3161 3170 := cell 3161 3170 29618 29621 80586 29689 29692 80614 446 449 1153 5622 n3161 n3170 pi3161 pi3170 (by decide)
  have c3170 : Closed constant 3170 3195 := cell 3170 3195 29689 29692 80614 29888 29891 80693 449 452 1155 5630 n3170 n3195 pi3170 pi3195 (by decide)
  have c3195 : Closed constant 3195 3219 := cell 3195 3219 29888 29891 80693 30078 30081 80768 452 455 1160 5652 n3195 n3219 pi3195 pi3219 (by decide)
  have c3219 : Closed constant 3219 3244 := cell 3219 3244 30078 30081 80768 30276 30279 80845 455 457 1166 5673 n3219 n3244 pi3219 pi3244 (by decide)
  have c3244 : Closed constant 3244 3261 := cell 3244 3261 30276 30279 80845 30410 30413 80897 457 461 1171 5695 n3244 n3261 pi3244 pi3261 (by decide)
  have c3261 : Closed constant 3261 3294 := cell 3261 3294 30410 30413 80897 30671 30674 80998 461 462 1175 5710 n3261 n3294 pi3261 pi3294 (by decide)
  have c3294 : Closed constant 3294 3303 := cell 3294 3303 30671 30674 80998 30742 30745 81025 462 464 1183 5739 n3294 n3303 pi3294 pi3303 (by decide)
  have c3303 : Closed constant 3303 3320 := cell 3303 3320 30742 30745 81025 30877 30880 81077 464 467 1185 5747 n3303 n3320 pi3303 pi3320 (by decide)
  have c3320 : Closed constant 3320 3344 := cell 3320 3344 30877 30880 81077 31066 31069 81149 467 471 1188 5761 n3320 n3344 pi3320 pi3344 (by decide)
  have c3344 : Closed constant 3344 3378 := cell 3344 3378 31066 31069 81149 31334 31337 81250 471 476 1194 5782 n3344 n3378 pi3344 pi3378 (by decide)
  have c3378 : Closed constant 3378 3419 := cell 3378 3419 31334 31337 81250 31657 31660 81371 476 480 1202 5812 n3378 n3419 pi3378 pi3419 (by decide)
  have c3419 : Closed constant 3419 3453 := cell 3419 3453 31657 31660 81371 31924 31927 81469 480 482 1211 5847 n3419 n3453 pi3419 pi3453 (by decide)
  have c3453 : Closed constant 3453 3470 := cell 3453 3470 31924 31927 81469 32058 32061 81519 482 487 1218 5876 n3453 n3470 pi3453 pi3470 (by decide)
  have c3470 : Closed constant 3470 3512 := cell 3470 3512 32058 32061 81519 32387 32390 81639 487 490 1222 5890 n3470 n3512 pi3470 pi3512 (by decide)
  have c3512 : Closed constant 3512 3537 := cell 3512 3537 32387 32390 81639 32583 32586 81710 490 494 1231 5926 n3512 n3537 pi3512 pi3537 (by decide)
  have c3537 : Closed constant 3537 3571 := cell 3537 3571 32583 32586 81710 32849 32852 81806 494 500 1236 5947 n3537 n3571 pi3537 pi3571 (by decide)
  have c3571 : Closed constant 3571 3621 := cell 3571 3621 32849 32852 81806 33240 33243 81945 500 506 1244 5975 n3571 n3621 pi3571 pi3621 (by decide)
  exact ⟨pi3621,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c2657 c2661) (SchoenfeldBridge.join c2669 c2677)) (SchoenfeldBridge.join (SchoenfeldBridge.join c2693 c2725) (SchoenfeldBridge.join c2766 c2806))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c2863 c2921) (SchoenfeldBridge.join c2970 c3020)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3061 c3103) (SchoenfeldBridge.join c3136 c3161)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3170 c3195) (SchoenfeldBridge.join c3219 c3244)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3261 c3294) (SchoenfeldBridge.join c3303 c3320))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3344 c3378) (SchoenfeldBridge.join c3419 c3453)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3470 c3512) (SchoenfeldBridge.join c3537 c3571)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step3621 : Step 3621 5690 506 749 := by
  intro pi3621
  have pi3671 : primeCount 3671 = 512 := by
    have hd : countDiff 3621 50 = 6 := by decide +kernel
    exact (count_add 3621 50 (by decide)).trans (by rw [pi3621,hd])
  have pi3722 : primeCount 3722 = 519 := by
    have hd : countDiff 3671 51 = 7 := by decide +kernel
    exact (count_add 3671 51 (by decide)).trans (by rw [pi3671,hd])
  have pi3781 : primeCount 3781 = 526 := by
    have hd : countDiff 3722 59 = 7 := by decide +kernel
    exact (count_add 3722 59 (by decide)).trans (by rw [pi3722,hd])
  have pi3840 : primeCount 3840 = 532 := by
    have hd : countDiff 3781 59 = 6 := by decide +kernel
    exact (count_add 3781 59 (by decide)).trans (by rw [pi3781,hd])
  have pi3891 : primeCount 3891 = 539 := by
    have hd : countDiff 3840 51 = 7 := by decide +kernel
    exact (count_add 3840 51 (by decide)).trans (by rw [pi3840,hd])
  have pi3951 : primeCount 3951 = 548 := by
    have hd : countDiff 3891 60 = 9 := by decide +kernel
    exact (count_add 3891 60 (by decide)).trans (by rw [pi3891,hd])
  have pi4027 : primeCount 4027 = 557 := by
    have hd : countDiff 3951 76 = 9 := by decide +kernel
    exact (count_add 3951 76 (by decide)).trans (by rw [pi3951,hd])
  have pi4104 : primeCount 4104 = 565 := by
    have hd : countDiff 4027 77 = 8 := by decide +kernel
    exact (count_add 4027 77 (by decide)).trans (by rw [pi4027,hd])
  have pi4173 : primeCount 4173 = 573 := by
    have hd : countDiff 4104 69 = 8 := by decide +kernel
    exact (count_add 4104 69 (by decide)).trans (by rw [pi4104,hd])
  have pi4241 : primeCount 4241 = 581 := by
    have hd : countDiff 4173 68 = 8 := by decide +kernel
    exact (count_add 4173 68 (by decide)).trans (by rw [pi4173,hd])
  have pi4310 : primeCount 4310 = 590 := by
    have hd : countDiff 4241 69 = 9 := by decide +kernel
    exact (count_add 4241 69 (by decide)).trans (by rw [pi4241,hd])
  have pi4387 : primeCount 4387 = 597 := by
    have hd : countDiff 4310 77 = 7 := by decide +kernel
    exact (count_add 4310 77 (by decide)).trans (by rw [pi4310,hd])
  have pi4448 : primeCount 4448 = 604 := by
    have hd : countDiff 4387 61 = 7 := by decide +kernel
    exact (count_add 4387 61 (by decide)).trans (by rw [pi4387,hd])
  have pi4508 : primeCount 4508 = 611 := by
    have hd : countDiff 4448 60 = 7 := by decide +kernel
    exact (count_add 4448 60 (by decide)).trans (by rw [pi4448,hd])
  have pi4569 : primeCount 4569 = 619 := by
    have hd : countDiff 4508 61 = 8 := by decide +kernel
    exact (count_add 4508 61 (by decide)).trans (by rw [pi4508,hd])
  have pi4638 : primeCount 4638 = 625 := by
    have hd : countDiff 4569 69 = 6 := by decide +kernel
    exact (count_add 4569 69 (by decide)).trans (by rw [pi4569,hd])
  have pi4690 : primeCount 4690 = 633 := by
    have hd : countDiff 4638 52 = 8 := by decide +kernel
    exact (count_add 4638 52 (by decide)).trans (by rw [pi4638,hd])
  have pi4759 : primeCount 4759 = 641 := by
    have hd : countDiff 4690 69 = 8 := by decide +kernel
    exact (count_add 4690 69 (by decide)).trans (by rw [pi4690,hd])
  have pi4829 : primeCount 4829 = 649 := by
    have hd : countDiff 4759 70 = 8 := by decide +kernel
    exact (count_add 4759 70 (by decide)).trans (by rw [pi4759,hd])
  have pi4899 : primeCount 4899 = 654 := by
    have hd : countDiff 4829 70 = 5 := by decide +kernel
    exact (count_add 4829 70 (by decide)).trans (by rw [pi4829,hd])
  have pi4943 : primeCount 4943 = 661 := by
    have hd : countDiff 4899 44 = 7 := by decide +kernel
    exact (count_add 4899 44 (by decide)).trans (by rw [pi4899,hd])
  have pi5004 : primeCount 5004 = 670 := by
    have hd : countDiff 4943 61 = 9 := by decide +kernel
    exact (count_add 4943 61 (by decide)).trans (by rw [pi4943,hd])
  have pi5082 : primeCount 5082 = 679 := by
    have hd : countDiff 5004 78 = 9 := by decide +kernel
    exact (count_add 5004 78 (by decide)).trans (by rw [pi5004,hd])
  have pi5161 : primeCount 5161 = 687 := by
    have hd : countDiff 5082 79 = 8 := by decide +kernel
    exact (count_add 5082 79 (by decide)).trans (by rw [pi5082,hd])
  have pi5231 : primeCount 5231 = 695 := by
    have hd : countDiff 5161 70 = 8 := by decide +kernel
    exact (count_add 5161 70 (by decide)).trans (by rw [pi5161,hd])
  have pi5301 : primeCount 5301 = 702 := by
    have hd : countDiff 5231 70 = 7 := by decide +kernel
    exact (count_add 5231 70 (by decide)).trans (by rw [pi5231,hd])
  have pi5363 : primeCount 5363 = 708 := by
    have hd : countDiff 5301 62 = 6 := by decide +kernel
    exact (count_add 5301 62 (by decide)).trans (by rw [pi5301,hd])
  have pi5416 : primeCount 5416 = 714 := by
    have hd : countDiff 5363 53 = 6 := by decide +kernel
    exact (count_add 5363 53 (by decide)).trans (by rw [pi5363,hd])
  have pi5469 : primeCount 5469 = 721 := by
    have hd : countDiff 5416 53 = 7 := by decide +kernel
    exact (count_add 5416 53 (by decide)).trans (by rw [pi5416,hd])
  have pi5531 : primeCount 5531 = 732 := by
    have hd : countDiff 5469 62 = 11 := by decide +kernel
    exact (count_add 5469 62 (by decide)).trans (by rw [pi5469,hd])
  have pi5627 : primeCount 5627 = 739 := by
    have hd : countDiff 5531 96 = 7 := by decide +kernel
    exact (count_add 5531 96 (by decide)).trans (by rw [pi5531,hd])
  have pi5690 : primeCount 5690 = 749 := by
    have hd : countDiff 5627 63 = 10 := by decide +kernel
    exact (count_add 5627 63 (by decide)).trans (by rw [pi5627,hd])
  have n3621 : Cert 3621 33240 33243 81945 := certify 3621 81945055050000000000000 81945055140000000000000 21034638650000000000000 21034638750000000000000 33240 33243 81945 (by decide +kernel)
  have n3671 : Cert 3671 33630 33633 82082 := certify 3671 82082193790000000000000 82082193880000000000000 21051360110000000000000 21051360210000000000000 33630 33633 82082 (by decide +kernel)
  have n3722 : Cert 3722 34027 34030 82220 := certify 3722 82220164330000000000000 82220164420000000000000 21068154830000000000000 21068154930000000000000 34027 34030 82220 (by decide +kernel)
  have n3781 : Cert 3781 34486 34489 82377 := certify 3781 82377437990000000000000 82377438080000000000000 21087264910000000000000 21087265010000000000000 34486 34489 82377 (by decide +kernel)
  have n3840 : Cert 3840 34944 34947 82532 := certify 3840 82532276410000000000000 82532276500000000000000 21106043490000000000000 21106043590000000000000 34944 34947 82532 (by decide +kernel)
  have n3891 : Cert 3891 35339 35342 82664 := certify 3891 82664214680000000000000 82664214770000000000000 21122016980000000000000 21122017090000000000000 35339 35342 82664 (by decide +kernel)
  have n3951 : Cert 3951 35803 35806 82817 := certify 3951 82817239860000000000000 82817239950000000000000 21140511530000000000000 21140511630000000000000 35803 35806 82817 (by decide +kernel)
  have n4027 : Cert 4027 36390 36393 83007 := certify 4027 83007769560000000000000 83007769650000000000000 21163491150000000000000 21163491250000000000000 36390 36393 83007 (by decide +kernel)
  have n4104 : Cert 4104 36983 36986 83197 := certify 4104 83197173820000000000000 83197173910000000000000 21186282810000000000000 21186282910000000000000 36983 36986 83197 (by decide +kernel)
  have n4173 : Cert 4173 37513 37516 83363 := certify 4173 83363904760000000000000 83363904850000000000000 21206303220000000000000 21206303320000000000000 37513 37516 83363 (by decide +kernel)
  have n4241 : Cert 4241 38035 38038 83525 := certify 4241 83525543650000000000000 83525543740000000000000 21225674000000000000000 21225674100000000000000 38035 38038 83525 (by decide +kernel)
  have n4310 : Cert 4310 38563 38566 83686 := certify 4310 83686931790000000000000 83686931880000000000000 21244977360000000000000 21244977460000000000000 38563 38566 83686 (by decide +kernel)
  have n4387 : Cert 4387 39151 39154 83864 := certify 4387 83864008970000000000000 83864009060000000000000 21266114490000000000000 21266114590000000000000 39151 39154 83864 (by decide +kernel)
  have n4448 : Cert 4448 39616 39619 84002 := certify 4448 84002098310000000000000 84002098400000000000000 21282566810000000000000 21282566910000000000000 39616 39619 84002 (by decide +kernel)
  have n4508 : Cert 4508 40073 40076 84136 := certify 4508 84136088710000000000000 84136088800000000000000 21298504940000000000000 21298505040000000000000 40073 40076 84136 (by decide +kernel)
  have n4569 : Cert 4569 40537 40540 84270 := certify 4569 84270496370000000000000 84270496460000000000000 21314467230000000000000 21314467330000000000000 40537 40540 84270 (by decide +kernel)
  have n4638 : Cert 4638 41060 41063 84420 := certify 4638 84420385130000000000000 84420385220000000000000 21332238050000000000000 21332238150000000000000 41060 41063 84420 (by decide +kernel)
  have n4690 : Cert 4690 41454 41457 84531 := certify 4690 84531878570000000000000 84531878660000000000000 21345436270000000000000 21345436370000000000000 41454 41457 84531 (by decide +kernel)
  have n4759 : Cert 4759 41976 41979 84677 := certify 4759 84677928370000000000000 84677928460000000000000 21362698840000000000000 21362698940000000000000 41976 41979 84677 (by decide +kernel)
  have n4829 : Cert 4829 42505 42508 84823 := certify 4829 84823946810000000000000 84823946900000000000000 21379927970000000000000 21379928070000000000000 42505 42508 84823 (by decide +kernel)
  have n4899 : Cert 4899 43033 43036 84967 := certify 4899 84967863770000000000000 84967863860000000000000 21396880140000000000000 21396880240000000000000 43033 43036 84967 (by decide +kernel)
  have n4943 : Cert 4943 43364 43367 85057 := certify 4943 85057277090000000000000 85057277180000000000000 21407397800000000000000 21407397900000000000000 43364 43367 85057 (by decide +kernel)
  have n5004 : Cert 5004 43823 43826 85179 := certify 5004 85179928670000000000000 85179928760000000000000 21421807300000000000000 21421807400000000000000 43823 43826 85179 (by decide +kernel)
  have n5082 : Cert 5082 44408 44411 85334 := certify 5082 85334601590000000000000 85334601680000000000000 21439949210000000000000 21439949310000000000000 44408 44411 85334 (by decide +kernel)
  have n5161 : Cert 5161 45000 45003 85488 := certify 5161 85488856340000000000000 85488856430000000000000 21458009350000000000000 21458009450000000000000 45000 45003 85488 (by decide +kernel)
  have n5231 : Cert 5231 45524 45527 85623 := certify 5231 85623577390000000000000 85623577480000000000000 21473755850000000000000 21473755950000000000000 45524 45527 85623 (by decide +kernel)
  have n5301 : Cert 5301 46046 46049 85756 := certify 5301 85756507560000000000000 85756507650000000000000 21489268760000000000000 21489268860000000000000 46046 46049 85756 (by decide +kernel)
  have n5363 : Cert 5363 46509 46512 85872 := certify 5363 85872787940000000000000 85872788030000000000000 21502818940000000000000 21502819040000000000000 46509 46512 85872 (by decide +kernel)
  have n5416 : Cert 5416 46904 46907 85971 := certify 5416 85971128100000000000000 85971128190000000000000 21514264230000000000000 21514264330000000000000 46904 46907 85971 (by decide +kernel)
  have n5469 : Cert 5469 47298 47301 86068 := certify 5469 86068510590000000000000 86068510680000000000000 21525585160000000000000 21525585260000000000000 47298 47301 86068 (by decide +kernel)
  have n5531 : Cert 5531 47759 47762 86181 := certify 5531 86181239050000000000000 86181239140000000000000 21538674120000000000000 21538674220000000000000 47759 47762 86181 (by decide +kernel)
  have n5627 : Cert 5627 48471 48474 86353 := certify 5627 86353317150000000000000 86353317240000000000000 21558621220000000000000 21558621320000000000000 48471 48474 86353 (by decide +kernel)
  have n5690 : Cert 5690 48937 48940 86464 := certify 5690 86464655230000000000000 86464655320000000000000 21571506230000000000000 21571506330000000000000 48937 48940 86464 (by decide +kernel)
  have c3621 : Closed constant 3621 3671 := cell 3621 3671 33240 33243 81945 33630 33633 82082 506 512 1255 6017 n3621 n3671 pi3621 pi3671 (by decide)
  have c3671 : Closed constant 3671 3722 := cell 3671 3722 33630 33633 82082 34027 34030 82220 512 519 1265 6058 n3671 n3722 pi3671 pi3722 (by decide)
  have c3722 : Closed constant 3722 3781 := cell 3722 3781 34027 34030 82220 34486 34489 82377 519 526 1276 6100 n3722 n3781 pi3722 pi3781 (by decide)
  have c3781 : Closed constant 3781 3840 := cell 3781 3840 34486 34489 82377 34944 34947 82532 526 532 1289 6148 n3781 n3840 pi3781 pi3840 (by decide)
  have c3840 : Closed constant 3840 3891 := cell 3840 3891 34944 34947 82532 35339 35342 82664 532 539 1301 6196 n3840 n3891 pi3840 pi3891 (by decide)
  have c3891 : Closed constant 3891 3951 := cell 3891 3951 35339 35342 82664 35803 35806 82817 539 548 1312 6237 n3891 n3951 pi3891 pi3951 (by decide)
  have c3951 : Closed constant 3951 4027 := cell 3951 4027 35803 35806 82817 36390 36393 83007 548 557 1324 6285 n3951 n4027 pi3951 pi4027 (by decide)
  have c4027 : Closed constant 4027 4104 := cell 4027 4104 36390 36393 83007 36983 36986 83197 557 565 1340 6345 n4027 n4104 pi4027 pi4104 (by decide)
  have c4104 : Closed constant 4104 4173 := cell 4104 4173 36983 36986 83197 37513 37516 83363 565 573 1356 6406 n4104 n4173 pi4104 pi4173 (by decide)
  have c4173 : Closed constant 4173 4241 := cell 4173 4241 37513 37516 83363 38035 38038 83525 573 581 1370 6459 n4173 n4241 pi4173 pi4241 (by decide)
  have c4241 : Closed constant 4241 4310 := cell 4241 4310 38035 38038 83525 38563 38566 83686 581 590 1384 6512 n4241 n4310 pi4241 pi4310 (by decide)
  have c4310 : Closed constant 4310 4387 := cell 4310 4387 38563 38566 83686 39151 39154 83864 590 597 1398 6565 n4310 n4387 pi4310 pi4387 (by decide)
  have c4387 : Closed constant 4387 4448 := cell 4387 4448 39151 39154 83864 39616 39619 84002 597 604 1413 6623 n4387 n4448 pi4387 pi4448 (by decide)
  have c4448 : Closed constant 4448 4508 := cell 4448 4508 39616 39619 84002 40073 40076 84136 604 611 1425 6669 n4448 n4508 pi4448 pi4508 (by decide)
  have c4508 : Closed constant 4508 4569 := cell 4508 4569 40073 40076 84136 40537 40540 84270 611 619 1437 6714 n4508 n4569 pi4508 pi4569 (by decide)
  have c4569 : Closed constant 4569 4638 := cell 4569 4638 40537 40540 84270 41060 41063 84420 619 625 1449 6759 n4569 n4638 pi4569 pi4638 (by decide)
  have c4638 : Closed constant 4638 4690 := cell 4638 4690 41060 41063 84420 41454 41457 84531 625 633 1463 6810 n4638 n4690 pi4638 pi4690 (by decide)
  have c4690 : Closed constant 4690 4759 := cell 4690 4759 41454 41457 84531 41976 41979 84677 633 641 1473 6848 n4690 n4759 pi4690 pi4759 (by decide)
  have c4759 : Closed constant 4759 4829 := cell 4759 4829 41976 41979 84677 42505 42508 84823 641 649 1486 6898 n4759 n4829 pi4759 pi4829 (by decide)
  have c4829 : Closed constant 4829 4899 := cell 4829 4899 42505 42508 84823 43033 43036 84967 649 654 1500 6949 n4829 n4899 pi4829 pi4899 (by decide)
  have c4899 : Closed constant 4899 4943 := cell 4899 4943 43033 43036 84967 43364 43367 85057 654 661 1513 6999 n4899 n4943 pi4899 pi4943 (by decide)
  have c4943 : Closed constant 4943 5004 := cell 4943 5004 43364 43367 85057 43823 43826 85179 661 670 1522 7030 n4943 n5004 pi4943 pi5004 (by decide)
  have c5004 : Closed constant 5004 5082 := cell 5004 5082 43823 43826 85179 44408 44411 85334 670 679 1533 7073 n5004 n5082 pi5004 pi5082 (by decide)
  have c5082 : Closed constant 5082 5161 := cell 5082 5161 44408 44411 85334 45000 45003 85488 679 687 1548 7128 n5082 n5161 pi5082 pi5161 (by decide)
  have c5161 : Closed constant 5161 5231 := cell 5161 5231 45000 45003 85488 45524 45527 85623 687 695 1563 7184 n5161 n5231 pi5161 pi5231 (by decide)
  have c5231 : Closed constant 5231 5301 := cell 5231 5301 45524 45527 85623 46046 46049 85756 695 702 1576 7232 n5231 n5301 pi5231 pi5301 (by decide)
  have c5301 : Closed constant 5301 5363 := cell 5301 5363 46046 46049 85756 46509 46512 85872 702 708 1589 7280 n5301 n5363 pi5301 pi5363 (by decide)
  have c5363 : Closed constant 5363 5416 := cell 5363 5416 46509 46512 85872 46904 46907 85971 708 714 1600 7323 n5363 n5416 pi5363 pi5416 (by decide)
  have c5416 : Closed constant 5416 5469 := cell 5416 5469 46904 46907 85971 47298 47301 86068 714 721 1610 7359 n5416 n5469 pi5416 pi5469 (by decide)
  have c5469 : Closed constant 5469 5531 := cell 5469 5531 47298 47301 86068 47759 47762 86181 721 732 1620 7395 n5469 n5531 pi5469 pi5531 (by decide)
  have c5531 : Closed constant 5531 5627 := cell 5531 5627 47759 47762 86181 48471 48474 86353 732 739 1631 7437 n5531 n5627 pi5531 pi5627 (by decide)
  have c5627 : Closed constant 5627 5690 := cell 5627 5690 48471 48474 86353 48937 48940 86464 739 749 1648 7501 n5627 n5690 pi5627 pi5690 (by decide)
  exact ⟨pi5690,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3621 c3671) (SchoenfeldBridge.join c3722 c3781)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3840 c3891) (SchoenfeldBridge.join c3951 c4027))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c4104 c4173) (SchoenfeldBridge.join c4241 c4310)) (SchoenfeldBridge.join (SchoenfeldBridge.join c4387 c4448) (SchoenfeldBridge.join c4508 c4569)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c4638 c4690) (SchoenfeldBridge.join c4759 c4829)) (SchoenfeldBridge.join (SchoenfeldBridge.join c4899 c4943) (SchoenfeldBridge.join c5004 c5082))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c5161 c5231) (SchoenfeldBridge.join c5301 c5363)) (SchoenfeldBridge.join (SchoenfeldBridge.join c5416 c5469) (SchoenfeldBridge.join c5531 c5627)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step5690 : Step 5690 9205 749 1141 := by
  intro pi5690
  have pi5778 : primeCount 5778 = 757 := by
    have hd : countDiff 5690 88 = 8 := by decide +kernel
    exact (count_add 5690 88 (by decide)).trans (by rw [pi5690,hd])
  have pi5850 : primeCount 5850 = 768 := by
    have hd : countDiff 5778 72 = 11 := by decide +kernel
    exact (count_add 5778 72 (by decide)).trans (by rw [pi5778,hd])
  have pi5947 : primeCount 5947 = 780 := by
    have hd : countDiff 5850 97 = 12 := by decide +kernel
    exact (count_add 5850 97 (by decide)).trans (by rw [pi5850,hd])
  have pi6054 : primeCount 6054 = 790 := by
    have hd : countDiff 5947 107 = 10 := by decide +kernel
    exact (count_add 5947 107 (by decide)).trans (by rw [pi5947,hd])
  have pi6143 : primeCount 6143 = 801 := by
    have hd : countDiff 6054 89 = 11 := by decide +kernel
    exact (count_add 6054 89 (by decide)).trans (by rw [pi6054,hd])
  have pi6242 : primeCount 6242 = 811 := by
    have hd : countDiff 6143 99 = 10 := by decide +kernel
    exact (count_add 6143 99 (by decide)).trans (by rw [pi6143,hd])
  have pi6331 : primeCount 6331 = 824 := by
    have hd : countDiff 6242 89 = 13 := by decide +kernel
    exact (count_add 6242 89 (by decide)).trans (by rw [pi6242,hd])
  have pi6447 : primeCount 6447 = 836 := by
    have hd : countDiff 6331 116 = 12 := by decide +kernel
    exact (count_add 6331 116 (by decide)).trans (by rw [pi6331,hd])
  have pi6555 : primeCount 6555 = 847 := by
    have hd : countDiff 6447 108 = 11 := by decide +kernel
    exact (count_add 6447 108 (by decide)).trans (by rw [pi6447,hd])
  have pi6655 : primeCount 6655 = 857 := by
    have hd : countDiff 6555 100 = 10 := by decide +kernel
    exact (count_add 6555 100 (by decide)).trans (by rw [pi6555,hd])
  have pi6745 : primeCount 6745 = 869 := by
    have hd : countDiff 6655 90 = 12 := by decide +kernel
    exact (count_add 6655 90 (by decide)).trans (by rw [pi6655,hd])
  have pi6853 : primeCount 6853 = 881 := by
    have hd : countDiff 6745 108 = 12 := by decide +kernel
    exact (count_add 6745 108 (by decide)).trans (by rw [pi6745,hd])
  have pi6962 : primeCount 6962 = 894 := by
    have hd : countDiff 6853 109 = 13 := by decide +kernel
    exact (count_add 6853 109 (by decide)).trans (by rw [pi6853,hd])
  have pi7079 : primeCount 7079 = 909 := by
    have hd : countDiff 6962 117 = 15 := by decide +kernel
    exact (count_add 6962 117 (by decide)).trans (by rw [pi6962,hd])
  have pi7215 : primeCount 7215 = 922 := by
    have hd : countDiff 7079 136 = 13 := by decide +kernel
    exact (count_add 7079 136 (by decide)).trans (by rw [pi7079,hd])
  have pi7334 : primeCount 7334 = 935 := by
    have hd : countDiff 7215 119 = 13 := by decide +kernel
    exact (count_add 7215 119 (by decide)).trans (by rw [pi7215,hd])
  have pi7452 : primeCount 7452 = 943 := by
    have hd : countDiff 7334 118 = 8 := by decide +kernel
    exact (count_add 7334 118 (by decide)).trans (by rw [pi7334,hd])
  have pi7526 : primeCount 7526 = 953 := by
    have hd : countDiff 7452 74 = 10 := by decide +kernel
    exact (count_add 7452 74 (by decide)).trans (by rw [pi7452,hd])
  have pi7617 : primeCount 7617 = 967 := by
    have hd : countDiff 7526 91 = 14 := by decide +kernel
    exact (count_add 7526 91 (by decide)).trans (by rw [pi7526,hd])
  have pi7745 : primeCount 7745 = 982 := by
    have hd : countDiff 7617 128 = 15 := by decide +kernel
    exact (count_add 7617 128 (by decide)).trans (by rw [pi7617,hd])
  have pi7882 : primeCount 7882 = 996 := by
    have hd : countDiff 7745 137 = 14 := by decide +kernel
    exact (count_add 7745 137 (by decide)).trans (by rw [pi7745,hd])
  have pi8011 : primeCount 8011 = 1009 := by
    have hd : countDiff 7882 129 = 13 := by decide +kernel
    exact (count_add 7882 129 (by decide)).trans (by rw [pi7882,hd])
  have pi8130 : primeCount 8130 = 1022 := by
    have hd : countDiff 8011 119 = 13 := by decide +kernel
    exact (count_add 8011 119 (by decide)).trans (by rw [pi8011,hd])
  have pi8250 : primeCount 8250 = 1035 := by
    have hd : countDiff 8130 120 = 13 := by decide +kernel
    exact (count_add 8130 120 (by decide)).trans (by rw [pi8130,hd])
  have pi8370 : primeCount 8370 = 1048 := by
    have hd : countDiff 8250 120 = 13 := by decide +kernel
    exact (count_add 8250 120 (by decide)).trans (by rw [pi8250,hd])
  have pi8490 : primeCount 8490 = 1059 := by
    have hd : countDiff 8370 120 = 11 := by decide +kernel
    exact (count_add 8370 120 (by decide)).trans (by rw [pi8370,hd])
  have pi8592 : primeCount 8592 = 1069 := by
    have hd : countDiff 8490 102 = 10 := by decide +kernel
    exact (count_add 8490 102 (by decide)).trans (by rw [pi8490,hd])
  have pi8685 : primeCount 8685 = 1081 := by
    have hd : countDiff 8592 93 = 12 := by decide +kernel
    exact (count_add 8592 93 (by decide)).trans (by rw [pi8592,hd])
  have pi8796 : primeCount 8796 = 1095 := by
    have hd : countDiff 8685 111 = 14 := by decide +kernel
    exact (count_add 8685 111 (by decide)).trans (by rw [pi8685,hd])
  have pi8926 : primeCount 8926 = 1109 := by
    have hd : countDiff 8796 130 = 14 := by decide +kernel
    exact (count_add 8796 130 (by decide)).trans (by rw [pi8796,hd])
  have pi9056 : primeCount 9056 = 1125 := by
    have hd : countDiff 8926 130 = 16 := by decide +kernel
    exact (count_add 8926 130 (by decide)).trans (by rw [pi8926,hd])
  have pi9205 : primeCount 9205 = 1141 := by
    have hd : countDiff 9056 149 = 16 := by decide +kernel
    exact (count_add 9056 149 (by decide)).trans (by rw [pi9056,hd])
  have n5690 : Cert 5690 48937 48940 86464 := certify 5690 86464655230000000000000 86464655320000000000000 21571506230000000000000 21571506330000000000000 48937 48940 86464 (by decide +kernel)
  have n5778 : Cert 5778 49588 49591 86618 := certify 5778 86618128770000000000000 86618128860000000000000 21589240350000000000000 21589240450000000000000 49588 49591 86618 (by decide +kernel)
  have n5850 : Cert 5850 50120 50123 86741 := certify 5850 86741969360000000000000 86741969450000000000000 21603527450000000000000 21603527550000000000000 50120 50123 86741 (by decide +kernel)
  have n5947 : Cert 5947 50835 50838 86906 := certify 5947 86906421650000000000000 86906421740000000000000 21622468290000000000000 21622468390000000000000 50835 50838 86906 (by decide +kernel)
  have n6054 : Cert 6054 51622 51625 87084 := certify 6054 87084744850000000000000 87084744940000000000000 21642966260000000000000 21642966360000000000000 51622 51625 87084 (by decide +kernel)
  have n6143 : Cert 6143 52276 52279 87230 := certify 6143 87230684970000000000000 87230685060000000000000 21659710630000000000000 21659710730000000000000 52276 52279 87230 (by decide +kernel)
  have n6242 : Cert 6242 53001 53004 87390 := certify 6242 87390559180000000000000 87390559270000000000000 21678021610000000000000 21678021710000000000000 53001 53004 87390 (by decide +kernel)
  have n6331 : Cert 6331 53653 53656 87532 := certify 6331 87532134760000000000000 87532134850000000000000 21694208830000000000000 21694208930000000000000 53653 53656 87532 (by decide +kernel)
  have n6447 : Cert 6447 54500 54503 87713 := certify 6447 87713701810000000000000 87713701900000000000000 21714930250000000000000 21714930350000000000000 54500 54503 87713 (by decide +kernel)
  have n6555 : Cert 6555 55287 55290 87879 := certify 6555 87879833920000000000000 87879834010000000000000 21733852600000000000000 21733852700000000000000 55287 55290 87879 (by decide +kernel)
  have n6655 : Cert 6655 56015 56018 88031 := certify 6655 88031237260000000000000 88031237350000000000000 21751066230000000000000 21751066330000000000000 56015 56018 88031 (by decide +kernel)
  have n6745 : Cert 6745 56669 56672 88165 := certify 6745 88165567640000000000000 88165567730000000000000 21766314000000000000000 21766314100000000000000 56669 56672 88165 (by decide +kernel)
  have n6853 : Cert 6853 57452 57455 88324 := certify 6853 88324417870000000000000 88324417960000000000000 21784315050000000000000 21784315150000000000000 57452 57455 88324 (by decide +kernel)
  have n6962 : Cert 6962 58241 58244 88482 := certify 6962 88482220640000000000000 88482220730000000000000 21802165380000000000000 21802165480000000000000 58241 58244 88482 (by decide +kernel)
  have n7079 : Cert 7079 59086 59089 88648 := certify 7079 88648879290000000000000 88648879380000000000000 21820982930000000000000 21820983030000000000000 59086 59089 88648 (by decide +kernel)
  have n7215 : Cert 7215 60067 60070 88839 := certify 7215 88839174670000000000000 88839174760000000000000 21842426110000000000000 21842426210000000000000 60067 60070 88839 (by decide +kernel)
  have n7334 : Cert 7334 60924 60927 89002 := certify 7334 89002763440000000000000 89002763530000000000000 21860823220000000000000 21860823320000000000000 60924 60927 89002 (by decide +kernel)
  have n7452 : Cert 7452 61771 61774 89162 := certify 7452 89162377270000000000000 89162377360000000000000 21878740740000000000000 21878740840000000000000 61771 61774 89162 (by decide +kernel)
  have n7526 : Cert 7526 62302 62305 89261 := certify 7526 89261189670000000000000 89261189760000000000000 21889816900000000000000 21889817000000000000000 62302 62305 89261 (by decide +kernel)
  have n7617 : Cert 7617 62954 62957 89381 := certify 7617 89381378660000000000000 89381378750000000000000 21903272710000000000000 21903272810000000000000 62954 62957 89381 (by decide +kernel)
  have n7745 : Cert 7745 63870 63873 89548 := certify 7745 89548027480000000000000 89548027570000000000000 21921900040000000000000 21921900140000000000000 63870 63873 89548 (by decide +kernel)
  have n7882 : Cert 7882 64848 64851 89723 := certify 7882 89723369530000000000000 89723369620000000000000 21941461680000000000000 21941461780000000000000 64848 64851 89723 (by decide +kernel)
  have n8011 : Cert 8011 65767 65770 89885 := certify 8011 89885708720000000000000 89885708810000000000000 21959538630000000000000 21959538730000000000000 65767 65770 89885 (by decide +kernel)
  have n8130 : Cert 8130 66614 66617 90033 := certify 8130 90033161980000000000000 90033162070000000000000 21975929710000000000000 21975929810000000000000 66614 66617 90033 (by decide +kernel)
  have n8250 : Cert 8250 67466 67469 90179 := certify 8250 90179684750000000000000 90179684840000000000000 21992190800000000000000 21992190900000000000000 67466 67469 90179 (by decide +kernel)
  have n8370 : Cert 8370 68317 68320 90324 := certify 8370 90324091590000000000000 90324091680000000000000 22008191220000000000000 22008191320000000000000 68317 68320 90324 (by decide +kernel)
  have n8490 : Cert 8490 69167 69170 90466 := certify 8490 90466442750000000000000 90466442840000000000000 22023938860000000000000 22023938960000000000000 69167 69170 90466 (by decide +kernel)
  have n8592 : Cert 8592 69888 69891 90585 := certify 8592 90585868120000000000000 90585868210000000000000 22037131220000000000000 22037131320000000000000 69888 69891 90585 (by decide +kernel)
  have n8685 : Cert 8685 70545 70548 90693 := certify 8685 90693526740000000000000 90693526830000000000000 22049008870000000000000 22049008970000000000000 70545 70548 90693 (by decide +kernel)
  have n8796 : Cert 8796 71327 71330 90820 := certify 8796 90820523470000000000000 90820523560000000000000 22063001920000000000000 22063002020000000000000 71327 71330 90820 (by decide +kernel)
  have n8926 : Cert 8926 72243 72246 90967 := certify 8926 90967236410000000000000 90967236500000000000000 22079143050000000000000 22079143150000000000000 72243 72246 90967 (by decide +kernel)
  have n9056 : Cert 9056 73157 73160 91111 := certify 9056 91111827960000000000000 91111828050000000000000 22095025330000000000000 22095025430000000000000 73157 73160 91111 (by decide +kernel)
  have n9205 : Cert 9205 74202 74205 91275 := certify 9205 91275020890000000000000 91275020980000000000000 22112920590000000000000 22112920690000000000000 74202 74205 91275 (by decide +kernel)
  have c5690 : Closed constant 5690 5778 := cell 5690 5778 48937 48940 86464 49588 49591 86618 749 757 1660 7543 n5690 n5778 pi5690 pi5778 (by decide)
  have c5778 : Closed constant 5778 5850 := cell 5778 5850 49588 49591 86618 50120 50123 86741 757 768 1675 7601 n5778 n5850 pi5778 pi5850 (by decide)
  have c5850 : Closed constant 5850 5947 := cell 5850 5947 50120 50123 86741 50835 50838 86906 768 780 1688 7648 n5850 n5947 pi5850 pi5947 (by decide)
  have c5947 : Closed constant 5947 6054 := cell 5947 6054 50835 50838 86906 51622 51625 87084 780 790 1705 7711 n5947 n6054 pi5947 pi6054 (by decide)
  have c6054 : Closed constant 6054 6143 := cell 6054 6143 51622 51625 87084 52276 52279 87230 790 801 1724 7780 n6054 n6143 pi6054 pi6143 (by decide)
  have c6143 : Closed constant 6143 6242 := cell 6143 6242 52276 52279 87230 53001 53004 87390 801 811 1740 7837 n6143 n6242 pi6143 pi6242 (by decide)
  have c6242 : Closed constant 6242 6331 := cell 6242 6331 53001 53004 87390 53653 53656 87532 811 824 1757 7900 n6242 n6331 pi6242 pi6331 (by decide)
  have c6331 : Closed constant 6331 6447 := cell 6331 6447 53653 53656 87532 54500 54503 87713 824 836 1772 7956 n6331 n6447 pi6331 pi6447 (by decide)
  have c6447 : Closed constant 6447 6555 := cell 6447 6555 54500 54503 87713 55287 55290 87879 836 847 1792 8029 n6447 n6555 pi6447 pi6555 (by decide)
  have c6555 : Closed constant 6555 6655 := cell 6555 6655 55287 55290 87879 56015 56018 88031 847 857 1811 8096 n6555 n6655 pi6555 pi6655 (by decide)
  have c6655 : Closed constant 6655 6745 := cell 6655 6745 56015 56018 88031 56669 56672 88165 857 869 1827 8157 n6655 n6745 pi6655 pi6745 (by decide)
  have c6745 : Closed constant 6745 6853 := cell 6745 6853 56669 56672 88165 57452 57455 88324 869 881 1842 8212 n6745 n6853 pi6745 pi6853 (by decide)
  have c6853 : Closed constant 6853 6962 := cell 6853 6962 57452 57455 88324 58241 58244 88482 881 894 1861 8278 n6853 n6962 pi6853 pi6962 (by decide)
  have c6962 : Closed constant 6962 7079 := cell 6962 7079 58241 58244 88482 59086 59089 88648 894 909 1879 8343 n6962 n7079 pi6962 pi7079 (by decide)
  have c7079 : Closed constant 7079 7215 := cell 7079 7215 59086 59089 88648 60067 60070 88839 909 922 1898 8413 n7079 n7215 pi7079 pi7215 (by decide)
  have c7215 : Closed constant 7215 7334 := cell 7215 7334 60067 60070 88839 60924 60927 89002 922 935 1920 8494 n7215 n7334 pi7215 pi7334 (by decide)
  have c7334 : Closed constant 7334 7452 := cell 7334 7452 60924 60927 89002 61771 61774 89162 935 943 1939 8563 n7334 n7452 pi7334 pi7452 (by decide)
  have c7452 : Closed constant 7452 7526 := cell 7452 7526 61771 61774 89162 62302 62305 89261 943 953 1959 8632 n7452 n7526 pi7452 pi7526 (by decide)
  have c7526 : Closed constant 7526 7617 := cell 7526 7617 62302 62305 89261 62954 62957 89381 953 967 1971 8675 n7526 n7617 pi7526 pi7617 (by decide)
  have c7617 : Closed constant 7617 7745 := cell 7617 7745 62954 62957 89381 63870 63873 89548 967 982 1985 8727 n7617 n7745 pi7617 pi7745 (by decide)
  have c7745 : Closed constant 7745 7882 := cell 7745 7882 63870 63873 89548 64848 64851 89723 982 996 2005 8800 n7745 n7882 pi7745 pi7882 (by decide)
  have c7882 : Closed constant 7882 8011 := cell 7882 8011 64848 64851 89723 65767 65770 89885 996 1009 2027 8878 n7882 n8011 pi7882 pi8011 (by decide)
  have c8011 : Closed constant 8011 8130 := cell 8011 8130 65767 65770 89885 66614 66617 90033 1009 1022 2047 8950 n8011 n8130 pi8011 pi8130 (by decide)
  have c8130 : Closed constant 8130 8250 := cell 8130 8250 66614 66617 90033 67466 67469 90179 1022 1035 2066 9016 n8130 n8250 pi8130 pi8250 (by decide)
  have c8250 : Closed constant 8250 8370 := cell 8250 8370 67466 67469 90179 68317 68320 90324 1035 1048 2084 9082 n8250 n8370 pi8250 pi8370 (by decide)
  have c8370 : Closed constant 8370 8490 := cell 8370 8490 68317 68320 90324 69167 69170 90466 1048 1059 2103 9148 n8370 n8490 pi8370 pi8490 (by decide)
  have c8490 : Closed constant 8490 8592 := cell 8490 8592 69167 69170 90466 69888 69891 90585 1059 1069 2121 9214 n8490 n8592 pi8490 pi8592 (by decide)
  have c8592 : Closed constant 8592 8685 := cell 8592 8685 69888 69891 90585 70545 70548 90693 1069 1081 2137 9269 n8592 n8685 pi8592 pi8685 (by decide)
  have c8685 : Closed constant 8685 8796 := cell 8685 8796 70545 70548 90693 71327 71330 90820 1081 1095 2151 9319 n8685 n8796 pi8685 pi8796 (by decide)
  have c8796 : Closed constant 8796 8926 := cell 8796 8926 71327 71330 90820 72243 72246 90967 1095 1109 2167 9378 n8796 n8926 pi8796 pi8926 (by decide)
  have c8926 : Closed constant 8926 9056 := cell 8926 9056 72243 72246 90967 73157 73160 91111 1109 1125 2187 9447 n8926 n9056 pi8926 pi9056 (by decide)
  have c9056 : Closed constant 9056 9205 := cell 9056 9205 73157 73160 91111 74202 74205 91275 1125 1141 2206 9516 n9056 n9205 pi9056 pi9205 (by decide)
  exact ⟨pi9205,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c5690 c5778) (SchoenfeldBridge.join c5850 c5947)) (SchoenfeldBridge.join (SchoenfeldBridge.join c6054 c6143) (SchoenfeldBridge.join c6242 c6331))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c6447 c6555) (SchoenfeldBridge.join c6655 c6745)) (SchoenfeldBridge.join (SchoenfeldBridge.join c6853 c6962) (SchoenfeldBridge.join c7079 c7215)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c7334 c7452) (SchoenfeldBridge.join c7526 c7617)) (SchoenfeldBridge.join (SchoenfeldBridge.join c7745 c7882) (SchoenfeldBridge.join c8011 c8130))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c8250 c8370) (SchoenfeldBridge.join c8490 c8592)) (SchoenfeldBridge.join (SchoenfeldBridge.join c8685 c8796) (SchoenfeldBridge.join c8926 c9056)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step9205 : Step 9205 15262 1141 1780 := by
  intro pi9205
  have pi9354 : primeCount 9354 = 1158 := by
    have hd : countDiff 9205 149 = 17 := by decide +kernel
    exact (count_add 9205 149 (by decide)).trans (by rw [pi9205,hd])
  have pi9513 : primeCount 9513 = 1178 := by
    have hd : countDiff 9354 159 = 20 := by decide +kernel
    exact (count_add 9354 159 (by decide)).trans (by rw [pi9354,hd])
  have pi9700 : primeCount 9700 = 1197 := by
    have hd : countDiff 9513 187 = 19 := by decide +kernel
    exact (count_add 9513 187 (by decide)).trans (by rw [pi9513,hd])
  have pi9878 : primeCount 9878 = 1218 := by
    have hd : countDiff 9700 178 = 21 := by decide +kernel
    exact (count_add 9700 178 (by decide)).trans (by rw [pi9700,hd])
  have pi10075 : primeCount 10075 = 1236 := by
    have hd : countDiff 9878 197 = 18 := by decide +kernel
    exact (count_add 9878 197 (by decide)).trans (by rw [pi9878,hd])
  have pi10245 : primeCount 10245 = 1255 := by
    have hd : countDiff 10075 170 = 19 := by decide +kernel
    exact (count_add 10075 170 (by decide)).trans (by rw [pi10075,hd])
  have pi10424 : primeCount 10424 = 1274 := by
    have hd : countDiff 10245 179 = 19 := by decide +kernel
    exact (count_add 10245 179 (by decide)).trans (by rw [pi10245,hd])
  have pi10604 : primeCount 10604 = 1293 := by
    have hd : countDiff 10424 180 = 19 := by decide +kernel
    exact (count_add 10424 180 (by decide)).trans (by rw [pi10424,hd])
  have pi10784 : primeCount 10784 = 1313 := by
    have hd : countDiff 10604 180 = 20 := by decide +kernel
    exact (count_add 10604 180 (by decide)).trans (by rw [pi10604,hd])
  have pi10973 : primeCount 10973 = 1332 := by
    have hd : countDiff 10784 189 = 19 := by decide +kernel
    exact (count_add 10784 189 (by decide)).trans (by rw [pi10784,hd])
  have pi11154 : primeCount 11154 = 1350 := by
    have hd : countDiff 10973 181 = 18 := by decide +kernel
    exact (count_add 10973 181 (by decide)).trans (by rw [pi10973,hd])
  have pi11326 : primeCount 11326 = 1369 := by
    have hd : countDiff 11154 172 = 19 := by decide +kernel
    exact (count_add 11154 172 (by decide)).trans (by rw [pi11154,hd])
  have pi11506 : primeCount 11506 = 1388 := by
    have hd : countDiff 11326 180 = 19 := by decide +kernel
    exact (count_add 11326 180 (by decide)).trans (by rw [pi11326,hd])
  have pi11688 : primeCount 11688 = 1402 := by
    have hd : countDiff 11506 182 = 14 := by decide +kernel
    exact (count_add 11506 182 (by decide)).trans (by rw [pi11506,hd])
  have pi11823 : primeCount 11823 = 1417 := by
    have hd : countDiff 11688 135 = 15 := by decide +kernel
    exact (count_add 11688 135 (by decide)).trans (by rw [pi11688,hd])
  have pi11966 : primeCount 11966 = 1434 := by
    have hd : countDiff 11823 143 = 17 := by decide +kernel
    exact (count_add 11823 143 (by decide)).trans (by rw [pi11823,hd])
  have pi12129 : primeCount 12129 = 1452 := by
    have hd : countDiff 11966 163 = 18 := by decide +kernel
    exact (count_add 11966 163 (by decide)).trans (by rw [pi11966,hd])
  have pi12301 : primeCount 12301 = 1471 := by
    have hd : countDiff 12129 172 = 19 := by decide +kernel
    exact (count_add 12129 172 (by decide)).trans (by rw [pi12129,hd])
  have pi12483 : primeCount 12483 = 1489 := by
    have hd : countDiff 12301 182 = 18 := by decide +kernel
    exact (count_add 12301 182 (by decide)).trans (by rw [pi12301,hd])
  have pi12657 : primeCount 12657 = 1512 := by
    have hd : countDiff 12483 174 = 23 := by decide +kernel
    exact (count_add 12483 174 (by decide)).trans (by rw [pi12483,hd])
  have pi12878 : primeCount 12878 = 1532 := by
    have hd : countDiff 12657 221 = 20 := by decide +kernel
    exact (count_add 12657 221 (by decide)).trans (by rw [pi12657,hd])
  have pi13071 : primeCount 13071 = 1556 := by
    have hd : countDiff 12878 193 = 24 := by decide +kernel
    exact (count_add 12878 193 (by decide)).trans (by rw [pi12878,hd])
  have pi13303 : primeCount 13303 = 1579 := by
    have hd : countDiff 13071 232 = 23 := by decide +kernel
    exact (count_add 13071 232 (by decide)).trans (by rw [pi13071,hd])
  have pi13526 : primeCount 13526 = 1602 := by
    have hd : countDiff 13303 223 = 23 := by decide +kernel
    exact (count_add 13303 223 (by decide)).trans (by rw [pi13303,hd])
  have pi13749 : primeCount 13749 = 1625 := by
    have hd : countDiff 13526 223 = 23 := by decide +kernel
    exact (count_add 13526 223 (by decide)).trans (by rw [pi13526,hd])
  have pi13972 : primeCount 13972 = 1650 := by
    have hd : countDiff 13749 223 = 25 := by decide +kernel
    exact (count_add 13749 223 (by decide)).trans (by rw [pi13749,hd])
  have pi14215 : primeCount 14215 = 1671 := by
    have hd : countDiff 13972 243 = 21 := by decide +kernel
    exact (count_add 13972 243 (by decide)).trans (by rw [pi13972,hd])
  have pi14421 : primeCount 14421 = 1690 := by
    have hd : countDiff 14215 206 = 19 := by decide +kernel
    exact (count_add 14215 206 (by decide)).trans (by rw [pi14215,hd])
  have pi14607 : primeCount 14607 = 1710 := by
    have hd : countDiff 14421 186 = 20 := by decide +kernel
    exact (count_add 14421 186 (by decide)).trans (by rw [pi14421,hd])
  have pi14802 : primeCount 14802 = 1734 := by
    have hd : countDiff 14607 195 = 24 := by decide +kernel
    exact (count_add 14607 195 (by decide)).trans (by rw [pi14607,hd])
  have pi15036 : primeCount 15036 = 1757 := by
    have hd : countDiff 14802 234 = 23 := by decide +kernel
    exact (count_add 14802 234 (by decide)).trans (by rw [pi14802,hd])
  have pi15262 : primeCount 15262 = 1780 := by
    have hd : countDiff 15036 226 = 23 := by decide +kernel
    exact (count_add 15036 226 (by decide)).trans (by rw [pi15036,hd])
  have n9205 : Cert 9205 74202 74205 91275 := certify 9205 91275020890000000000000 91275020980000000000000 22112920590000000000000 22112920690000000000000 74202 74205 91275 (by decide +kernel)
  have n9354 : Cert 9354 75246 75249 91435 := certify 9354 91435593340000000000000 91435593430000000000000 22130497290000000000000 22130497390000000000000 75246 75249 91435 (by decide +kernel)
  have n9513 : Cert 9513 76358 76361 91604 := certify 9513 91604145590000000000000 91604145680000000000000 22148914310000000000000 22148914410000000000000 76358 76361 91604 (by decide +kernel)
  have n9700 : Cert 9700 77663 77666 91798 := certify 9700 91798811600000000000000 91798811690000000000000 22170142550000000000000 22170142640000000000000 77663 77666 91798 (by decide +kernel)
  have n9878 : Cert 9878 78903 78906 91980 := certify 9878 91980653370000000000000 91980653460000000000000 22189931680000000000000 22189931780000000000000 78903 78906 91980 (by decide +kernel)
  have n10075 : Cert 10075 80272 80275 92178 := certify 10075 92178123820000000000000 92178123910000000000000 22211377360000000000000 22211377460000000000000 80272 80275 92178 (by decide +kernel)
  have n10245 : Cert 10245 81451 81454 92345 := certify 10245 92345450560000000000000 92345450650000000000000 22229513450000000000000 22229513550000000000000 81451 81454 92345 (by decide +kernel)
  have n10424 : Cert 10424 82691 82694 92518 := certify 10424 92518661140000000000000 92518661230000000000000 22248252690000000000000 22248252790000000000000 82691 82694 92518 (by decide +kernel)
  have n10604 : Cert 10604 83935 83938 92689 := certify 10604 92689865630000000000000 92689865720000000000000 22266740450000000000000 22266740550000000000000 83935 83938 92689 (by decide +kernel)
  have n10784 : Cert 10784 85177 85180 92858 := certify 10784 92858188290000000000000 92858188380000000000000 22284883750000000000000 22284883850000000000000 85177 85180 92858 (by decide +kernel)
  have n10973 : Cert 10973 86478 86481 93031 := certify 10973 93031929840000000000000 93031929930000000000000 22303576680000000000000 22303576780000000000000 86478 86481 93031 (by decide +kernel)
  have n11154 : Cert 11154 87722 87725 93195 := certify 11154 93195534520000000000000 93195534610000000000000 22321147100000000000000 22321147200000000000000 87722 87725 93195 (by decide +kernel)
  have n11326 : Cert 11326 88902 88905 93348 := certify 11326 93348562420000000000000 93348562510000000000000 22337553720000000000000 22337553820000000000000 88902 88905 93348 (by decide +kernel)
  have n11506 : Cert 11506 90135 90138 93506 := certify 11506 93506239130000000000000 93506239220000000000000 22354430650000000000000 22354430750000000000000 90135 90138 93506 (by decide +kernel)
  have n11688 : Cert 11688 91380 91383 93663 := certify 11688 93663179490000000000000 93663179580000000000000 22371200530000000000000 22371200630000000000000 91380 91383 93663 (by decide +kernel)
  have n11823 : Cert 11823 92302 92305 93778 := certify 11823 93778020610000000000000 93778020700000000000000 22383454090000000000000 22383454190000000000000 92302 92305 93778 (by decide +kernel)
  have n11966 : Cert 11966 93277 93280 93898 := certify 11966 93898245690000000000000 93898245780000000000000 22396266060000000000000 22396266160000000000000 93277 93280 93898 (by decide +kernel)
  have n12129 : Cert 12129 94387 94390 94033 := certify 12129 94033545540000000000000 94033545630000000000000 22410664890000000000000 22410664990000000000000 94387 94390 94033 (by decide +kernel)
  have n12301 : Cert 12301 95557 95560 94174 := certify 12301 94174358340000000000000 94174358430000000000000 22425628430000000000000 22425628530000000000000 95557 95560 94174 (by decide +kernel)
  have n12483 : Cert 12483 96793 96796 94321 := certify 12483 94321229930000000000000 94321230020000000000000 22441211990000000000000 22441212090000000000000 96793 96796 94321 (by decide +kernel)
  have n12657 : Cert 12657 97973 97976 94459 := certify 12657 94459656960000000000000 94459657050000000000000 22455877350000000000000 22455877450000000000000 97973 97976 94459 (by decide +kernel)
  have n12878 : Cert 12878 99469 99472 94632 := certify 12878 94632757040000000000000 94632757130000000000000 22474185880000000000000 22474185970000000000000 99469 99472 94632 (by decide +kernel)
  have n13071 : Cert 13071 100773 100776 94781 := certify 13071 94781513100000000000000 94781513190000000000000 22489892830000000000000 22489892930000000000000 100773 100776 94781 (by decide +kernel)
  have n13303 : Cert 13303 102338 102341 94957 := certify 13303 94957448480000000000000 94957448570000000000000 22508437830000000000000 22508437930000000000000 102338 102341 94957 (by decide +kernel)
  have n13526 : Cert 13526 103840 103843 95123 := certify 13526 95123690340000000000000 95123690430000000000000 22525929510000000000000 22525929610000000000000 103840 103843 95123 (by decide +kernel)
  have n13749 : Cert 13749 105339 105342 95287 := certify 13749 95287213690000000000000 95287213780000000000000 22543105350000000000000 22543105450000000000000 105339 105342 95287 (by decide +kernel)
  have n13972 : Cert 13972 106835 106838 95448 := certify 13972 95448106010000000000000 95448106100000000000000 22559976100000000000000 22559976200000000000000 106835 106838 95448 (by decide +kernel)
  have n14215 : Cert 14215 108463 108466 95620 := certify 14215 95620530200000000000000 95620530290000000000000 22578024510000000000000 22578024600000000000000 108463 108466 95620 (by decide +kernel)
  have n14421 : Cert 14421 109841 109844 95764 := certify 14421 95764407520000000000000 95764407610000000000000 22593059890000000000000 22593059990000000000000 109841 109844 95764 (by decide +kernel)
  have n14607 : Cert 14607 111083 111086 95892 := certify 14607 95892561400000000000000 95892561490000000000000 22606433150000000000000 22606433250000000000000 111083 111086 95892 (by decide +kernel)
  have n14802 : Cert 14802 112384 112387 96025 := certify 14802 96025175810000000000000 96025175900000000000000 22620253080000000000000 22620253180000000000000 112384 112387 96025 (by decide +kernel)
  have n15036 : Cert 15036 113942 113945 96182 := certify 15036 96182026000000000000000 96182026090000000000000 22636574030000000000000 22636574130000000000000 113942 113945 96182 (by decide +kernel)
  have n15262 : Cert 15262 115445 115448 96331 := certify 15262 96331213530000000000000 96331213620000000000000 22652072970000000000000 22652073070000000000000 115445 115448 96331 (by decide +kernel)
  have c9205 : Closed constant 9205 9354 := cell 9205 9354 74202 74205 91275 75246 75249 91435 1141 1158 2229 9594 n9205 n9354 pi9205 pi9354 (by decide)
  have c9354 : Closed constant 9354 9513 := cell 9354 9513 75246 75249 91435 76358 76361 91604 1158 1178 2250 9671 n9354 n9513 pi9354 pi9513 (by decide)
  have c9513 : Closed constant 9513 9700 := cell 9513 9700 76358 76361 91604 77663 77666 91798 1178 1197 2274 9753 n9513 n9700 pi9513 pi9700 (by decide)
  have c9700 : Closed constant 9700 9878 := cell 9700 9878 77663 77666 91798 78903 78906 91980 1197 1218 2301 9848 n9700 n9878 pi9700 pi9878 (by decide)
  have c9878 : Closed constant 9878 10075 := cell 9878 10075 78903 78906 91980 80272 80275 92178 1218 1236 2326 9938 n9878 n10075 pi9878 pi10075 (by decide)
  have c10075 : Closed constant 10075 10245 := cell 10075 10245 80272 80275 92178 81451 81454 92345 1236 1255 2355 10037 n10075 n10245 pi10075 pi10245 (by decide)
  have c10245 : Closed constant 10245 10424 := cell 10245 10424 81451 81454 92345 82691 82694 92518 1255 1274 2379 10121 n10245 n10424 pi10245 pi10424 (by decide)
  have c10424 : Closed constant 10424 10604 := cell 10424 10604 82691 82694 92518 83935 83938 92689 1274 1293 2404 10209 n10424 n10604 pi10424 pi10604 (by decide)
  have c10604 : Closed constant 10604 10784 := cell 10604 10784 83935 83938 92689 85177 85180 92858 1293 1313 2429 10297 n10604 n10784 pi10604 pi10784 (by decide)
  have c10784 : Closed constant 10784 10973 := cell 10784 10973 85177 85180 92858 86478 86481 93031 1313 1332 2454 10384 n10784 n10973 pi10784 pi10973 (by decide)
  have c10973 : Closed constant 10973 11154 := cell 10973 11154 86478 86481 93031 87722 87725 93195 1332 1350 2480 10475 n10973 n11154 pi10973 pi11154 (by decide)
  have c11154 : Closed constant 11154 11326 := cell 11154 11326 87722 87725 93195 88902 88905 93348 1350 1369 2505 10561 n11154 n11326 pi11154 pi11326 (by decide)
  have c11326 : Closed constant 11326 11506 := cell 11326 11506 88902 88905 93348 90135 90138 93506 1369 1388 2528 10642 n11326 n11506 pi11326 pi11506 (by decide)
  have c11506 : Closed constant 11506 11688 := cell 11506 11688 90135 90138 93506 91380 91383 93663 1388 1402 2552 10726 n11506 n11688 pi11506 pi11688 (by decide)
  have c11688 : Closed constant 11688 11823 := cell 11688 11823 91380 91383 93663 92302 92305 93778 1402 1417 2577 10811 n11688 n11823 pi11688 pi11823 (by decide)
  have c11823 : Closed constant 11823 11966 := cell 11823 11966 92302 92305 93778 93277 93280 93898 1417 1434 2595 10873 n11823 n11966 pi11823 pi11966 (by decide)
  have c11966 : Closed constant 11966 12129 := cell 11966 12129 93277 93280 93898 94387 94390 94033 1434 1452 2614 10938 n11966 n12129 pi11966 pi12129 (by decide)
  have c12129 : Closed constant 12129 12301 := cell 12129 12301 94387 94390 94033 95557 95560 94174 1452 1471 2636 11013 n12129 n12301 pi12129 pi12301 (by decide)
  have c12301 : Closed constant 12301 12483 := cell 12301 12483 95557 95560 94174 96793 96796 94321 1471 1489 2658 11090 n12301 n12483 pi12301 pi12483 (by decide)
  have c12483 : Closed constant 12483 12657 := cell 12483 12657 96793 96796 94321 97973 97976 94459 1489 1512 2682 11172 n12483 n12657 pi12483 pi12657 (by decide)
  have c12657 : Closed constant 12657 12878 := cell 12657 12878 97973 97976 94459 99469 99472 94632 1512 1532 2704 11250 n12657 n12878 pi12657 pi12878 (by decide)
  have c12878 : Closed constant 12878 13071 := cell 12878 13071 99469 99472 94632 100773 100776 94781 1532 1556 2733 11348 n12878 n13071 pi12878 pi13071 (by decide)
  have c13071 : Closed constant 13071 13303 := cell 13071 13303 100773 100776 94781 102338 102341 94957 1556 1579 2758 11432 n13071 n13303 pi13071 pi13303 (by decide)
  have c13303 : Closed constant 13303 13526 := cell 13303 13526 102338 102341 94957 103840 103843 95123 1579 1602 2787 11533 n13303 n13526 pi13303 pi13526 (by decide)
  have c13526 : Closed constant 13526 13749 := cell 13526 13749 103840 103843 95123 105339 105342 95287 1602 1625 2815 11630 n13526 n13749 pi13526 pi13749 (by decide)
  have c13749 : Closed constant 13749 13972 := cell 13749 13972 105339 105342 95287 106835 106838 95448 1625 1650 2843 11725 n13749 n13972 pi13749 pi13972 (by decide)
  have c13972 : Closed constant 13972 14215 := cell 13972 14215 106835 106838 95448 108463 108466 95620 1650 1671 2871 11820 n13972 n14215 pi13972 pi14215 (by decide)
  have c14215 : Closed constant 14215 14421 := cell 14215 14421 108463 108466 95620 109841 109844 95764 1671 1690 2901 11922 n14215 n14421 pi14215 pi14421 (by decide)
  have c14421 : Closed constant 14421 14607 := cell 14421 14607 109841 109844 95764 111083 111086 95892 1690 1710 2927 12008 n14421 n14607 pi14421 pi14607 (by decide)
  have c14607 : Closed constant 14607 14802 := cell 14607 14802 111083 111086 95892 112384 112387 96025 1710 1734 2949 12085 n14607 n14802 pi14607 pi14802 (by decide)
  have c14802 : Closed constant 14802 15036 := cell 14802 15036 112384 112387 96025 113942 113945 96182 1734 1757 2973 12166 n14802 n15036 pi14802 pi15036 (by decide)
  have c15036 : Closed constant 15036 15262 := cell 15036 15262 113942 113945 96182 115445 115448 96331 1757 1780 3002 12262 n15036 n15262 pi15036 pi15262 (by decide)
  exact ⟨pi15262,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c9205 c9354) (SchoenfeldBridge.join c9513 c9700)) (SchoenfeldBridge.join (SchoenfeldBridge.join c9878 c10075) (SchoenfeldBridge.join c10245 c10424))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c10604 c10784) (SchoenfeldBridge.join c10973 c11154)) (SchoenfeldBridge.join (SchoenfeldBridge.join c11326 c11506) (SchoenfeldBridge.join c11688 c11823)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c11966 c12129) (SchoenfeldBridge.join c12301 c12483)) (SchoenfeldBridge.join (SchoenfeldBridge.join c12657 c12878) (SchoenfeldBridge.join c13071 c13303))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c13526 c13749) (SchoenfeldBridge.join c13972 c14215)) (SchoenfeldBridge.join (SchoenfeldBridge.join c14421 c14607) (SchoenfeldBridge.join c14802 c15036)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step15262 : Step 15262 25127 1780 2774 := by
  intro pi15262
  have pi15488 : primeCount 15488 = 1808 := by
    have hd : countDiff 15262 226 = 28 := by decide +kernel
    exact (count_add 15262 226 (by decide)).trans (by rw [pi15262,hd])
  have pi15762 : primeCount 15762 = 1838 := by
    have hd : countDiff 15488 274 = 30 := by decide +kernel
    exact (count_add 15488 274 (by decide)).trans (by rw [pi15488,hd])
  have pi16057 : primeCount 16057 = 1866 := by
    have hd : countDiff 15762 295 = 28 := by decide +kernel
    exact (count_add 15762 295 (by decide)).trans (by rw [pi15762,hd])
  have pi16334 : primeCount 16334 = 1894 := by
    have hd : countDiff 16057 277 = 28 := by decide +kernel
    exact (count_add 16057 277 (by decide)).trans (by rw [pi16057,hd])
  have pi16611 : primeCount 16611 = 1921 := by
    have hd : countDiff 16334 277 = 27 := by decide +kernel
    exact (count_add 16334 277 (by decide)).trans (by rw [pi16334,hd])
  have pi16878 : primeCount 16878 = 1945 := by
    have hd : countDiff 16611 267 = 24 := by decide +kernel
    exact (count_add 16611 267 (by decide)).trans (by rw [pi16611,hd])
  have pi17117 : primeCount 17117 = 1973 := by
    have hd : countDiff 16878 239 = 28 := by decide +kernel
    exact (count_add 16878 239 (by decide)).trans (by rw [pi16878,hd])
  have pi17394 : primeCount 17394 = 2001 := by
    have hd : countDiff 17117 277 = 28 := by decide +kernel
    exact (count_add 17117 277 (by decide)).trans (by rw [pi17117,hd])
  have pi17672 : primeCount 17672 = 2030 := by
    have hd : countDiff 17394 278 = 29 := by decide +kernel
    exact (count_add 17394 278 (by decide)).trans (by rw [pi17394,hd])
  have pi17961 : primeCount 17961 = 2059 := by
    have hd : countDiff 17672 289 = 29 := by decide +kernel
    exact (count_add 17672 289 (by decide)).trans (by rw [pi17672,hd])
  have pi18250 : primeCount 18250 = 2090 := by
    have hd : countDiff 17961 289 = 31 := by decide +kernel
    exact (count_add 17961 289 (by decide)).trans (by rw [pi17961,hd])
  have pi18560 : primeCount 18560 = 2125 := by
    have hd : countDiff 18250 310 = 35 := by decide +kernel
    exact (count_add 18250 310 (by decide)).trans (by rw [pi18250,hd])
  have pi18909 : primeCount 18909 = 2150 := by
    have hd : countDiff 18560 349 = 25 := by decide +kernel
    exact (count_add 18560 349 (by decide)).trans (by rw [pi18560,hd])
  have pi19162 : primeCount 19162 = 2173 := by
    have hd : countDiff 18909 253 = 23 := by decide +kernel
    exact (count_add 18909 253 (by decide)).trans (by rw [pi18909,hd])
  have pi19393 : primeCount 19393 = 2196 := by
    have hd : countDiff 19162 231 = 23 := by decide +kernel
    exact (count_add 19162 231 (by decide)).trans (by rw [pi19162,hd])
  have pi19624 : primeCount 19624 = 2225 := by
    have hd : countDiff 19393 231 = 29 := by decide +kernel
    exact (count_add 19393 231 (by decide)).trans (by rw [pi19393,hd])
  have pi19915 : primeCount 19915 = 2251 := by
    have hd : countDiff 19624 291 = 26 := by decide +kernel
    exact (count_add 19624 291 (by decide)).trans (by rw [pi19624,hd])
  have pi20177 : primeCount 20177 = 2283 := by
    have hd : countDiff 19915 262 = 32 := by decide +kernel
    exact (count_add 19915 262 (by decide)).trans (by rw [pi19915,hd])
  have pi20499 : primeCount 20499 = 2313 := by
    have hd : countDiff 20177 322 = 30 := by decide +kernel
    exact (count_add 20177 322 (by decide)).trans (by rw [pi20177,hd])
  have pi20802 : primeCount 20802 = 2342 := by
    have hd : countDiff 20499 303 = 29 := by decide +kernel
    exact (count_add 20499 303 (by decide)).trans (by rw [pi20499,hd])
  have pi21096 : primeCount 21096 = 2371 := by
    have hd : countDiff 20802 294 = 29 := by decide +kernel
    exact (count_add 20802 294 (by decide)).trans (by rw [pi20802,hd])
  have pi21390 : primeCount 21390 = 2400 := by
    have hd : countDiff 21096 294 = 29 := by decide +kernel
    exact (count_add 21096 294 (by decide)).trans (by rw [pi21096,hd])
  have pi21684 : primeCount 21684 = 2434 := by
    have hd : countDiff 21390 294 = 34 := by decide +kernel
    exact (count_add 21390 294 (by decide)).trans (by rw [pi21390,hd])
  have pi22028 : primeCount 22028 = 2467 := by
    have hd : countDiff 21684 344 = 33 := by decide +kernel
    exact (count_add 21684 344 (by decide)).trans (by rw [pi21684,hd])
  have pi22364 : primeCount 22364 = 2502 := by
    have hd : countDiff 22028 336 = 35 := by decide +kernel
    exact (count_add 22028 336 (by decide)).trans (by rw [pi22028,hd])
  have pi22720 : primeCount 22720 = 2538 := by
    have hd : countDiff 22364 356 = 36 := by decide +kernel
    exact (count_add 22364 356 (by decide)).trans (by rw [pi22364,hd])
  have pi23087 : primeCount 23087 = 2579 := by
    have hd : countDiff 22720 367 = 41 := by decide +kernel
    exact (count_add 22720 367 (by decide)).trans (by rw [pi22720,hd])
  have pi23505 : primeCount 23505 = 2613 := by
    have hd : countDiff 23087 418 = 34 := by decide +kernel
    exact (count_add 23087 418 (by decide)).trans (by rw [pi23087,hd])
  have pi23854 : primeCount 23854 = 2652 := by
    have hd : countDiff 23505 349 = 39 := by decide +kernel
    exact (count_add 23505 349 (by decide)).trans (by rw [pi23505,hd])
  have pi24253 : primeCount 24253 = 2699 := by
    have hd : countDiff 23854 399 = 47 := by decide +kernel
    exact (count_add 23854 399 (by decide)).trans (by rw [pi23854,hd])
  have pi24735 : primeCount 24735 = 2737 := by
    have hd : countDiff 24253 482 = 38 := by decide +kernel
    exact (count_add 24253 482 (by decide)).trans (by rw [pi24253,hd])
  have pi25127 : primeCount 25127 = 2774 := by
    have hd : countDiff 24735 392 = 37 := by decide +kernel
    exact (count_add 24735 392 (by decide)).trans (by rw [pi24735,hd])
  have n15262 : Cert 15262 115445 115448 96331 := certify 15262 96331213530000000000000 96331213620000000000000 22652072970000000000000 22652073070000000000000 115445 115448 96331 (by decide +kernel)
  have n15488 : Cert 15488 116945 116948 96478 := certify 15488 96478208050000000000000 96478208140000000000000 22667320620000000000000 22667320720000000000000 116945 116948 96478 (by decide +kernel)
  have n15762 : Cert 15762 118761 118764 96653 := certify 15762 96653572540000000000000 96653572630000000000000 22685480710000000000000 22685480810000000000000 118761 118764 96653 (by decide +kernel)
  have n16057 : Cert 16057 120712 120715 96839 := certify 16057 96839001660000000000000 96839001750000000000000 22704647250000000000000 22704647350000000000000 120712 120715 96839 (by decide +kernel)
  have n16334 : Cert 16334 122542 122545 97010 := certify 16334 97010040990000000000000 97010041080000000000000 22722293910000000000000 22722294010000000000000 122542 122545 97010 (by decide +kernel)
  have n16611 : Cert 16611 124367 124370 97178 := certify 16611 97178204010000000000000 97178204100000000000000 22739613500000000000000 22739613600000000000000 124367 124370 97178 (by decide +kernel)
  have n16878 : Cert 16878 126124 126127 97337 := certify 16878 97337662730000000000000 97337662820000000000000 22756008950000000000000 22756009050000000000000 126124 126127 97337 (by decide +kernel)
  have n17117 : Cert 17117 127695 127698 97478 := certify 17117 97478273960000000000000 97478274050000000000000 22770444240000000000000 22770444340000000000000 127695 127698 97478 (by decide +kernel)
  have n17394 : Cert 17394 129512 129515 97638 := certify 17394 97638805940000000000000 97638806030000000000000 22786899190000000000000 22786899290000000000000 129512 129515 97638 (by decide +kernel)
  have n17672 : Cert 17672 131333 131336 97797 := certify 17672 97797367410000000000000 97797367500000000000000 22803125610000000000000 22803125710000000000000 131333 131336 97797 (by decide +kernel)
  have n17961 : Cert 17961 133222 133225 97959 := certify 17961 97959580150000000000000 97959580240000000000000 22819698490000000000000 22819698590000000000000 133222 133225 97959 (by decide +kernel)
  have n18250 : Cert 18250 135109 135112 98119 := certify 18250 98119203550000000000000 98119203640000000000000 22835980050000000000000 22835980150000000000000 135109 135112 98119 (by decide +kernel)
  have n18560 : Cert 18560 137129 137132 98287 := certify 18560 98287640020000000000000 98287640110000000000000 22853131840000000000000 22853131940000000000000 137129 137132 98287 (by decide +kernel)
  have n18909 : Cert 18909 139399 139402 98473 := certify 18909 98473932740000000000000 98473932830000000000000 22872067730000000000000 22872067830000000000000 139399 139402 98473 (by decide +kernel)
  have n19162 : Cert 19162 141043 141046 98606 := certify 19162 98606844260000000000000 98606844350000000000000 22885555760000000000000 22885555860000000000000 141043 141046 98606 (by decide +kernel)
  have n19393 : Cert 19393 142541 142544 98726 := certify 19393 98726674510000000000000 98726674600000000000000 22897700710000000000000 22897700810000000000000 142541 142544 98726 (by decide +kernel)
  have n19624 : Cert 19624 144038 144041 98845 := certify 19624 98845085810000000000000 98845085900000000000000 22909687370000000000000 22909687470000000000000 144038 144041 98845 (by decide +kernel)
  have n19915 : Cert 19915 145920 145923 98992 := certify 19915 98992284910000000000000 98992285000000000000000 22924568190000000000000 22924568290000000000000 145920 145923 98992 (by decide +kernel)
  have n20177 : Cert 20177 147613 147616 99122 := certify 20177 99122986160000000000000 99122986250000000000000 22937762660000000000000 22937762760000000000000 147613 147616 99122 (by decide +kernel)
  have n20499 : Cert 20499 149690 149693 99281 := certify 20499 99281313790000000000000 99281313880000000000000 22953722760000000000000 22953722860000000000000 149690 149693 99281 (by decide +kernel)
  have n20802 : Cert 20802 151642 151645 99428 := certify 20802 99428044100000000000000 99428044190000000000000 22968491100000000000000 22968491200000000000000 151642 151645 99428 (by decide +kernel)
  have n21096 : Cert 21096 153533 153536 99568 := certify 21096 99568387240000000000000 99568387330000000000000 22982596200000000000000 22982596290000000000000 153533 153536 99568 (by decide +kernel)
  have n21390 : Cert 21390 155422 155425 99706 := certify 21390 99706787980000000000000 99706788070000000000000 22996486610000000000000 22996486710000000000000 155422 155425 99706 (by decide +kernel)
  have n21684 : Cert 21684 157308 157311 99843 := certify 21684 99843299360000000000000 99843299450000000000000 23010168530000000000000 23010168630000000000000 157308 157311 99843 (by decide +kernel)
  have n22028 : Cert 22028 159511 159514 100000 := certify 22028 100000696460000000000000 100000696550000000000000 23025920530000000000000 23025920630000000000000 159511 159514 100000 (by decide +kernel)
  have n22364 : Cert 22364 161660 161663 100152 := certify 22364 100152077980000000000000 100152078070000000000000 23041047130000000000000 23041047230000000000000 161660 161663 100152 (by decide +kernel)
  have n22720 : Cert 22720 163933 163936 100310 := certify 22720 100310008680000000000000 100310008770000000000000 23056803800000000000000 23056803900000000000000 163933 163936 100310 (by decide +kernel)
  have n23087 : Cert 23087 166273 166276 100470 := certify 23087 100470249630000000000000 100470249720000000000000 23072765630000000000000 23072765720000000000000 166273 166276 100470 (by decide +kernel)
  have n23505 : Cert 23505 168933 168936 100649 := certify 23505 100649684390000000000000 100649684480000000000000 23090609190000000000000 23090609290000000000000 168933 168936 100649 (by decide +kernel)
  have n23854 : Cert 23854 171150 171153 100797 := certify 23854 100797071930000000000000 100797072020000000000000 23105242090000000000000 23105242190000000000000 171150 171153 100797 (by decide +kernel)
  have n24253 : Cert 24253 173682 173685 100962 := certify 24253 100962955960000000000000 100962956050000000000000 23121685790000000000000 23121685890000000000000 173682 173685 100962 (by decide +kernel)
  have n24735 : Cert 24735 176734 176737 101159 := certify 24735 101159745190000000000000 101159745280000000000000 23141158050000000000000 23141158150000000000000 176734 176737 101159 (by decide +kernel)
  have n25127 : Cert 25127 179212 179215 101316 := certify 25127 101316982400000000000000 101316982490000000000000 23156689440000000000000 23156689540000000000000 179212 179215 101316 (by decide +kernel)
  have c15262 : Closed constant 15262 15488 := cell 15262 15488 115445 115448 96331 116945 116948 96478 1780 1808 3029 12353 n15262 n15488 pi15262 pi15488 (by decide)
  have c15488 : Closed constant 15488 15762 := cell 15488 15762 116945 116948 96478 118761 118764 96653 1808 1838 3056 12445 n15488 n15762 pi15488 pi15762 (by decide)
  have c15762 : Closed constant 15762 16057 := cell 15762 16057 118761 118764 96653 120712 120715 96839 1838 1866 3088 12554 n15762 n16057 pi15762 pi16057 (by decide)
  have c16057 : Closed constant 16057 16334 := cell 16057 16334 120712 120715 96839 122542 122545 97010 1866 1894 3123 12671 n16057 n16334 pi16057 pi16334 (by decide)
  have c16334 : Closed constant 16334 16611 := cell 16334 16611 122542 122545 97010 124367 124370 97178 1894 1921 3155 12780 n16334 n16611 pi16334 pi16611 (by decide)
  have c16611 : Closed constant 16611 16878 := cell 16611 16878 124367 124370 97178 126124 126127 97337 1921 1945 3188 12888 n16611 n16878 pi16611 pi16878 (by decide)
  have c16878 : Closed constant 16878 17117 := cell 16878 17117 126124 126127 97337 127695 127698 97478 1945 1973 3218 12991 n16878 n17117 pi16878 pi17117 (by decide)
  have c17117 : Closed constant 17117 17394 := cell 17117 17394 127695 127698 97478 129512 129515 97638 1973 2001 3246 13083 n17117 n17394 pi17117 pi17394 (by decide)
  have c17394 : Closed constant 17394 17672 := cell 17394 17672 129512 129515 97638 131333 131336 97797 2001 2030 3277 13188 n17394 n17672 pi17394 pi17672 (by decide)
  have c17672 : Closed constant 17672 17961 := cell 17672 17961 131333 131336 97797 133222 133225 97959 2030 2059 3309 13293 n17672 n17961 pi17672 pi17961 (by decide)
  have c17961 : Closed constant 17961 18250 := cell 17961 18250 133222 133225 97959 135109 135112 98119 2059 2090 3341 13401 n17961 n18250 pi17961 pi18250 (by decide)
  have c18250 : Closed constant 18250 18560 := cell 18250 18560 135109 135112 98119 137129 137132 98287 2090 2125 3373 13509 n18250 n18560 pi18250 pi18560 (by decide)
  have c18560 : Closed constant 18560 18909 := cell 18560 18909 137129 137132 98287 139399 139402 98473 2125 2150 3408 13623 n18560 n18909 pi18560 pi18909 (by decide)
  have c18909 : Closed constant 18909 19162 := cell 18909 19162 139399 139402 98473 141043 141046 98606 2150 2173 3446 13750 n18909 n19162 pi18909 pi19162 (by decide)
  have c19162 : Closed constant 19162 19393 := cell 19162 19393 141043 141046 98606 142541 142544 98726 2173 2196 3474 13842 n19162 n19393 pi19162 pi19393 (by decide)
  have c19393 : Closed constant 19393 19624 := cell 19393 19624 142541 142544 98726 144038 144041 98845 2196 2225 3499 13925 n19393 n19624 pi19393 pi19624 (by decide)
  have c19624 : Closed constant 19624 19915 := cell 19624 19915 144038 144041 98845 145920 145923 98992 2225 2251 3524 14008 n19624 n19915 pi19624 pi19915 (by decide)
  have c19915 : Closed constant 19915 20177 := cell 19915 20177 145920 145923 98992 147613 147616 99122 2251 2283 3555 14112 n19915 n20177 pi19915 pi20177 (by decide)
  have c20177 : Closed constant 20177 20499 := cell 20177 20499 147613 147616 99122 149690 149693 99281 2283 2313 3583 14204 n20177 n20499 pi20177 pi20499 (by decide)
  have c20499 : Closed constant 20499 20802 := cell 20499 20802 149690 149693 99281 151642 151645 99428 2313 2342 3618 14317 n20499 n20802 pi20499 pi20802 (by decide)
  have c20802 : Closed constant 20802 21096 := cell 20802 21096 151642 151645 99428 153533 153536 99568 2342 2371 3650 14422 n20802 n21096 pi20802 pi21096 (by decide)
  have c21096 : Closed constant 21096 21390 := cell 21096 21390 153533 153536 99568 155422 155425 99706 2371 2400 3681 14524 n21096 n21390 pi21096 pi21390 (by decide)
  have c21390 : Closed constant 21390 21684 := cell 21390 21684 155422 155425 99706 157308 157311 99843 2400 2434 3711 14625 n21390 n21684 pi21390 pi21684 (by decide)
  have c21684 : Closed constant 21684 22028 := cell 21684 22028 157308 157311 99843 159511 159514 100000 2434 2467 3742 14725 n21684 n22028 pi21684 pi22028 (by decide)
  have c22028 : Closed constant 22028 22364 := cell 22028 22364 159511 159514 100000 161660 161663 100152 2467 2502 3777 14841 n22028 n22364 pi22028 pi22364 (by decide)
  have c22364 : Closed constant 22364 22720 := cell 22364 22720 161660 161663 100152 163933 163936 100310 2502 2538 3812 14954 n22364 n22720 pi22364 pi22720 (by decide)
  have c22720 : Closed constant 22720 23087 := cell 22720 23087 163933 163936 100310 166273 166276 100470 2538 2579 3848 15073 n22720 n23087 pi22720 pi23087 (by decide)
  have c23087 : Closed constant 23087 23505 := cell 23087 23505 166273 166276 100470 168933 168936 100649 2579 2613 3885 15194 n23087 n23505 pi23087 pi23505 (by decide)
  have c23505 : Closed constant 23505 23854 := cell 23505 23854 168933 168936 100649 171150 171153 100797 2613 2652 3927 15331 n23505 n23854 pi23505 pi23854 (by decide)
  have c23854 : Closed constant 23854 24253 := cell 23854 24253 171150 171153 100797 173682 173685 100962 2652 2699 3962 15444 n23854 n24253 pi23854 pi24253 (by decide)
  have c24253 : Closed constant 24253 24735 := cell 24253 24735 173682 173685 100962 176734 176737 101159 2699 2737 4002 15573 n24253 n24735 pi24253 pi24735 (by decide)
  have c24735 : Closed constant 24735 25127 := cell 24735 25127 176734 176737 101159 179212 179215 101316 2737 2774 4049 15727 n24735 n25127 pi24735 pi25127 (by decide)
  exact ⟨pi25127,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c15262 c15488) (SchoenfeldBridge.join c15762 c16057)) (SchoenfeldBridge.join (SchoenfeldBridge.join c16334 c16611) (SchoenfeldBridge.join c16878 c17117))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c17394 c17672) (SchoenfeldBridge.join c17961 c18250)) (SchoenfeldBridge.join (SchoenfeldBridge.join c18560 c18909) (SchoenfeldBridge.join c19162 c19393)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c19624 c19915) (SchoenfeldBridge.join c20177 c20499)) (SchoenfeldBridge.join (SchoenfeldBridge.join c20802 c21096) (SchoenfeldBridge.join c21390 c21684))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c22028 c22364) (SchoenfeldBridge.join c22720 c23087)) (SchoenfeldBridge.join (SchoenfeldBridge.join c23505 c23854) (SchoenfeldBridge.join c24253 c24735)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step25127 : Step 25127 40005 2774 4203 := by
  intro pi25127
  have pi25508 : primeCount 25508 = 2810 := by
    have hd : countDiff 25127 381 = 36 := by decide +kernel
    exact (count_add 25127 381 (by decide)).trans (by rw [pi25127,hd])
  have pi25879 : primeCount 25879 = 2847 := by
    have hd : countDiff 25508 371 = 37 := by decide +kernel
    exact (count_add 25508 371 (by decide)).trans (by rw [pi25508,hd])
  have pi26261 : primeCount 26261 = 2886 := by
    have hd : countDiff 25879 382 = 39 := by decide +kernel
    exact (count_add 25879 382 (by decide)).trans (by rw [pi25879,hd])
  have pi26664 : primeCount 26664 = 2922 := by
    have hd : countDiff 26261 403 = 36 := by decide +kernel
    exact (count_add 26261 403 (by decide)).trans (by rw [pi26261,hd])
  have pi27038 : primeCount 27038 = 2964 := by
    have hd : countDiff 26664 374 = 42 := by decide +kernel
    exact (count_add 26664 374 (by decide)).trans (by rw [pi26664,hd])
  have pi27472 : primeCount 27472 = 3001 := by
    have hd : countDiff 27038 434 = 37 := by decide +kernel
    exact (count_add 27038 434 (by decide)).trans (by rw [pi27038,hd])
  have pi27857 : primeCount 27857 = 3042 := by
    have hd : countDiff 27472 385 = 41 := by decide +kernel
    exact (count_add 27472 385 (by decide)).trans (by rw [pi27472,hd])
  have pi28283 : primeCount 28283 = 3080 := by
    have hd : countDiff 27857 426 = 38 := by decide +kernel
    exact (count_add 27857 426 (by decide)).trans (by rw [pi27857,hd])
  have pi28679 : primeCount 28679 = 3124 := by
    have hd : countDiff 28283 396 = 44 := by decide +kernel
    exact (count_add 28283 396 (by decide)).trans (by rw [pi28283,hd])
  have pi29137 : primeCount 29137 = 3167 := by
    have hd : countDiff 28679 458 = 43 := by decide +kernel
    exact (count_add 28679 458 (by decide)).trans (by rw [pi28679,hd])
  have pi29586 : primeCount 29586 = 3211 := by
    have hd : countDiff 29137 449 = 44 := by decide +kernel
    exact (count_add 29137 449 (by decide)).trans (by rw [pi29137,hd])
  have pi30046 : primeCount 30046 = 3248 := by
    have hd : countDiff 29586 460 = 37 := by decide +kernel
    exact (count_add 29586 460 (by decide)).trans (by rw [pi29586,hd])
  have pi30434 : primeCount 30434 = 3287 := by
    have hd : countDiff 30046 388 = 39 := by decide +kernel
    exact (count_add 30046 388 (by decide)).trans (by rw [pi30046,hd])
  have pi30843 : primeCount 30843 = 3325 := by
    have hd : countDiff 30434 409 = 38 := by decide +kernel
    exact (count_add 30434 409 (by decide)).trans (by rw [pi30434,hd])
  have pi31242 : primeCount 31242 = 3366 := by
    have hd : countDiff 30843 399 = 41 := by decide +kernel
    exact (count_add 30843 399 (by decide)).trans (by rw [pi30843,hd])
  have pi31672 : primeCount 31672 = 3407 := by
    have hd : countDiff 31242 430 = 41 := by decide +kernel
    exact (count_add 31242 430 (by decide)).trans (by rw [pi31242,hd])
  have pi32104 : primeCount 32104 = 3445 := by
    have hd : countDiff 31672 432 = 38 := by decide +kernel
    exact (count_add 31672 432 (by decide)).trans (by rw [pi31672,hd])
  have pi32504 : primeCount 32504 = 3488 := by
    have hd : countDiff 32104 400 = 43 := by decide +kernel
    exact (count_add 32104 400 (by decide)).trans (by rw [pi32104,hd])
  have pi32957 : primeCount 32957 = 3532 := by
    have hd : countDiff 32504 453 = 44 := by decide +kernel
    exact (count_add 32504 453 (by decide)).trans (by rw [pi32504,hd])
  have pi33422 : primeCount 33422 = 3579 := by
    have hd : countDiff 32957 465 = 47 := by decide +kernel
    exact (count_add 32957 465 (by decide)).trans (by rw [pi32957,hd])
  have pi33918 : primeCount 33918 = 3631 := by
    have hd : countDiff 33422 496 = 52 := by decide +kernel
    exact (count_add 33422 496 (by decide)).trans (by rw [pi33422,hd])
  have pi34468 : primeCount 34468 = 3680 := by
    have hd : countDiff 33918 550 = 49 := by decide +kernel
    exact (count_add 33918 550 (by decide)).trans (by rw [pi33918,hd])
  have pi34988 : primeCount 34988 = 3732 := by
    have hd : countDiff 34468 520 = 52 := by decide +kernel
    exact (count_add 34468 520 (by decide)).trans (by rw [pi34468,hd])
  have pi35540 : primeCount 35540 = 3785 := by
    have hd : countDiff 34988 552 = 53 := by decide +kernel
    exact (count_add 34988 552 (by decide)).trans (by rw [pi34988,hd])
  have pi36103 : primeCount 36103 = 3834 := by
    have hd : countDiff 35540 563 = 49 := by decide +kernel
    exact (count_add 35540 563 (by decide)).trans (by rw [pi35540,hd])
  have pi36625 : primeCount 36625 = 3882 := by
    have hd : countDiff 36103 522 = 48 := by decide +kernel
    exact (count_add 36103 522 (by decide)).trans (by rw [pi36103,hd])
  have pi37137 : primeCount 37137 = 3935 := by
    have hd : countDiff 36625 512 = 53 := by decide +kernel
    exact (count_add 36625 512 (by decide)).trans (by rw [pi36625,hd])
  have pi37702 : primeCount 37702 = 3993 := by
    have hd : countDiff 37137 565 = 58 := by decide +kernel
    exact (count_add 37137 565 (by decide)).trans (by rw [pi37137,hd])
  have pi38322 : primeCount 38322 = 4045 := by
    have hd : countDiff 37702 620 = 52 := by decide +kernel
    exact (count_add 37702 620 (by decide)).trans (by rw [pi37702,hd])
  have pi38879 : primeCount 38879 = 4096 := by
    have hd : countDiff 38322 557 = 51 := by decide +kernel
    exact (count_add 38322 557 (by decide)).trans (by rw [pi38322,hd])
  have pi39426 : primeCount 39426 = 4150 := by
    have hd : countDiff 38879 547 = 54 := by decide +kernel
    exact (count_add 38879 547 (by decide)).trans (by rw [pi38879,hd])
  have pi40005 : primeCount 40005 = 4203 := by
    have hd : countDiff 39426 579 = 53 := by decide +kernel
    exact (count_add 39426 579 (by decide)).trans (by rw [pi39426,hd])
  have n25127 : Cert 25127 179212 179215 101316 := certify 25127 101316982400000000000000 101316982490000000000000 23156689440000000000000 23156689540000000000000 179212 179215 101316 (by decide +kernel)
  have n25508 : Cert 25508 181617 181620 101467 := certify 25508 101467474030000000000000 101467474120000000000000 23171531970000000000000 23171532070000000000000 181617 181620 101467 (by decide +kernel)
  have n25879 : Cert 25879 183956 183959 101611 := certify 25879 101611871030000000000000 101611871120000000000000 23185752720000000000000 23185752820000000000000 183956 183959 101611 (by decide +kernel)
  have n26261 : Cert 26261 186360 186363 101758 := certify 26261 101758402230000000000000 101758402320000000000000 23200163010000000000000 23200163110000000000000 186360 186363 101758 (by decide +kernel)
  have n26664 : Cert 26664 188893 188896 101910 := certify 26664 101910696150000000000000 101910696240000000000000 23215118040000000000000 23215118140000000000000 188893 188896 101910 (by decide +kernel)
  have n27038 : Cert 27038 191240 191243 102049 := certify 27038 102049985580000000000000 102049985670000000000000 23228776500000000000000 23228776600000000000000 191240 191243 102049 (by decide +kernel)
  have n27472 : Cert 27472 193959 193962 102209 := certify 27472 102209225790000000000000 102209225880000000000000 23244368480000000000000 23244368580000000000000 193959 193962 102209 (by decide +kernel)
  have n27857 : Cert 27857 196368 196371 102348 := certify 27857 102348395560000000000000 102348395650000000000000 23257975380000000000000 23257975480000000000000 196368 196371 102348 (by decide +kernel)
  have n28283 : Cert 28283 199030 199033 102500 := certify 28283 102500161920000000000000 102500162010000000000000 23272792810000000000000 23272792910000000000000 199030 199033 102500 (by decide +kernel)
  have n28679 : Cert 28679 201501 201504 102639 := certify 28679 102639204220000000000000 102639204310000000000000 23286348700000000000000 23286348800000000000000 201501 201504 102639 (by decide +kernel)
  have n29137 : Cert 29137 204355 204358 102797 := certify 29137 102797641190000000000000 102797641280000000000000 23301773100000000000000 23301773200000000000000 204355 204358 102797 (by decide +kernel)
  have n29586 : Cert 29586 207148 207151 102950 := certify 29586 102950565510000000000000 102950565600000000000000 23316638290000000000000 23316638390000000000000 207148 207151 102950 (by decide +kernel)
  have n30046 : Cert 30046 210006 210009 103104 := certify 30046 103104848150000000000000 103104848240000000000000 23331613160000000000000 23331613260000000000000 210006 210009 103104 (by decide +kernel)
  have n30434 : Cert 30434 212413 212416 103233 := certify 30434 103233156790000000000000 103233156880000000000000 23344049910000000000000 23344050010000000000000 212413 212416 103233 (by decide +kernel)
  have n30843 : Cert 30843 214946 214949 103366 := certify 30843 103366650950000000000000 103366651040000000000000 23356972880000000000000 23356972980000000000000 214946 214949 103366 (by decide +kernel)
  have n31242 : Cert 31242 217415 217418 103495 := certify 31242 103495186180000000000000 103495186270000000000000 23369400040000000000000 23369400140000000000000 217415 217418 103495 (by decide +kernel)
  have n31672 : Cert 31672 220073 220076 103631 := certify 31672 103631882840000000000000 103631882930000000000000 23382599340000000000000 23382599440000000000000 220073 220076 103631 (by decide +kernel)
  have n32104 : Cert 32104 222739 222742 103767 := certify 32104 103767359070000000000000 103767359160000000000000 23395663640000000000000 23395663740000000000000 222739 222742 103767 (by decide +kernel)
  have n32504 : Cert 32504 225204 225207 103891 := certify 32504 103891184330000000000000 103891184420000000000000 23407589490000000000000 23407589590000000000000 225204 225207 103891 (by decide +kernel)
  have n32957 : Cert 32957 227993 227996 104029 := certify 32957 104029589560000000000000 104029589650000000000000 23420902760000000000000 23420902860000000000000 227993 227996 104029 (by decide +kernel)
  have n33422 : Cert 33422 230852 230855 104169 := certify 33422 104169696400000000000000 104169696490000000000000 23434361680000000000000 23434361780000000000000 230852 230855 104169 (by decide +kernel)
  have n33918 : Cert 33918 233897 233900 104317 := certify 33918 104317011210000000000000 104317011300000000000000 23448493500000000000000 23448493600000000000000 233897 233900 104317 (by decide +kernel)
  have n34468 : Cert 34468 237269 237272 104477 := certify 34468 104477866320000000000000 104477866410000000000000 23463901460000000000000 23463901560000000000000 237269 237272 104477 (by decide +kernel)
  have n34988 : Cert 34988 240452 240455 104627 := certify 34988 104627604200000000000000 104627604290000000000000 23478223220000000000000 23478223320000000000000 240452 240455 104627 (by decide +kernel)
  have n35540 : Cert 35540 243826 243829 104784 := certify 35540 104784140970000000000000 104784141060000000000000 23493173360000000000000 23493173460000000000000 243826 243829 104784 (by decide +kernel)
  have n36103 : Cert 36103 247262 247265 104941 := certify 36103 104941312390000000000000 104941312480000000000000 23508161670000000000000 23508161770000000000000 247262 247265 104941 (by decide +kernel)
  have n36625 : Cert 36625 250443 250446 105084 := certify 36625 105084863420000000000000 105084863510000000000000 23521831490000000000000 23521831590000000000000 250443 250446 105084 (by decide +kernel)
  have n37137 : Cert 37137 253560 253563 105223 := certify 37137 105223690520000000000000 105223690610000000000000 23535033730000000000000 23535033820000000000000 253560 253563 105223 (by decide +kernel)
  have n37702 : Cert 37702 256994 256997 105374 := certify 37702 105374684180000000000000 105374684270000000000000 23549373220000000000000 23549373320000000000000 256994 256997 105374 (by decide +kernel)
  have n38322 : Cert 38322 260756 260759 105537 := certify 38322 105537794180000000000000 105537794270000000000000 23564840300000000000000 23564840400000000000000 260756 260759 105537 (by decide +kernel)
  have n38879 : Cert 38879 264132 264135 105682 := certify 38879 105682095340000000000000 105682095430000000000000 23578503900000000000000 23578504000000000000000 264132 264135 105682 (by decide +kernel)
  have n39426 : Cert 39426 267442 267445 105821 := certify 39426 105821807720000000000000 105821807810000000000000 23591715230000000000000 23591715330000000000000 267442 267445 105821 (by decide +kernel)
  have n40005 : Cert 40005 270941 270944 105967 := certify 40005 105967597210000000000000 105967597300000000000000 23605482630000000000000 23605482730000000000000 270941 270944 105967 (by decide +kernel)
  have c25127 : Closed constant 25127 25508 := cell 25127 25508 179212 179215 101316 181617 181620 101467 2774 2810 4087 15851 n25127 n25508 pi25127 pi25508 (by decide)
  have c25508 : Closed constant 25508 25879 := cell 25508 25879 181617 181620 101467 183956 183959 101611 2810 2847 4124 15971 n25508 n25879 pi25508 pi25879 (by decide)
  have c25879 : Closed constant 25879 26261 := cell 25879 26261 183956 183959 101611 186360 186363 101758 2847 2886 4160 16086 n25879 n26261 pi25879 pi26261 (by decide)
  have c26261 : Closed constant 26261 26664 := cell 26261 26664 186360 186363 101758 188893 188896 101910 2886 2922 4197 16205 n26261 n26664 pi26261 pi26664 (by decide)
  have c26664 : Closed constant 26664 27038 := cell 26664 27038 188893 188896 101910 191240 191243 102049 2922 2964 4235 16329 n26664 n27038 pi26664 pi27038 (by decide)
  have c27038 : Closed constant 27038 27472 := cell 27038 27472 191240 191243 102049 193959 193962 102209 2964 3001 4271 16443 n27038 n27472 pi27038 pi27472 (by decide)
  have c27472 : Closed constant 27472 27857 := cell 27472 27857 193959 193962 102209 196368 196371 102348 3001 3042 4312 16574 n27472 n27857 pi27472 pi27857 (by decide)
  have c27857 : Closed constant 27857 28283 := cell 27857 28283 196368 196371 102348 199030 199033 102500 3042 3080 4348 16690 n27857 n28283 pi27857 pi28283 (by decide)
  have c28283 : Closed constant 28283 28679 := cell 28283 28679 199030 199033 102500 201501 201504 102639 3080 3124 4387 16817 n28283 n28679 pi28283 pi28679 (by decide)
  have c28679 : Closed constant 28679 29137 := cell 28679 29137 201501 201504 102639 204355 204358 102797 3124 3167 4424 16934 n28679 n29137 pi28679 pi29137 (by decide)
  have c29137 : Closed constant 29137 29586 := cell 29137 29586 204355 204358 102797 207148 207151 102950 3167 3211 4466 17069 n29137 n29586 pi29137 pi29586 (by decide)
  have c29586 : Closed constant 29586 30046 := cell 29586 30046 207148 207151 102950 210006 210009 103104 3211 3248 4507 17200 n29586 n30046 pi29586 pi30046 (by decide)
  have c30046 : Closed constant 30046 30434 := cell 30046 30434 210006 210009 103104 212413 212416 103233 3248 3287 4548 17333 n30046 n30434 pi30046 pi30434 (by decide)
  have c30434 : Closed constant 30434 30843 := cell 30434 30843 212413 212416 103233 214946 214949 103366 3287 3325 4584 17445 n30434 n30843 pi30434 pi30843 (by decide)
  have c30843 : Closed constant 30843 31242 := cell 30843 31242 214946 214949 103366 217415 217418 103495 3325 3366 4620 17562 n30843 n31242 pi30843 pi31242 (by decide)
  have c31242 : Closed constant 31242 31672 := cell 31242 31672 217415 217418 103495 220073 220076 103631 3366 3407 4656 17675 n31242 n31672 pi31242 pi31672 (by decide)
  have c31672 : Closed constant 31672 32104 := cell 31672 32104 220073 220076 103631 222739 222742 103767 3407 3445 4694 17796 n31672 n32104 pi31672 pi32104 (by decide)
  have c32104 : Closed constant 32104 32504 := cell 32104 32504 222739 222742 103767 225204 225207 103891 3445 3488 4732 17917 n32104 n32504 pi32104 pi32504 (by decide)
  have c32504 : Closed constant 32504 32957 := cell 32504 32957 225204 225207 103891 227993 227996 104029 3488 3532 4767 18028 n32504 n32957 pi32504 pi32957 (by decide)
  have c32957 : Closed constant 32957 33422 := cell 32957 33422 227993 227996 104029 230852 230855 104169 3532 3579 4807 18154 n32957 n33422 pi32957 pi33422 (by decide)
  have c33422 : Closed constant 33422 33918 := cell 33422 33918 230852 230855 104169 233897 233900 104317 3579 3631 4847 18281 n33422 n33918 pi33422 pi33918 (by decide)
  have c33918 : Closed constant 33918 34468 := cell 33918 34468 233897 233900 104317 237269 237272 104477 3631 3680 4890 18416 n33918 n34468 pi33918 pi34468 (by decide)
  have c34468 : Closed constant 34468 34988 := cell 34468 34988 237269 237272 104477 240452 240455 104627 3680 3732 4937 18565 n34468 n34988 pi34468 pi34988 (by decide)
  have c34988 : Closed constant 34988 35540 := cell 34988 35540 240452 240455 104627 243826 243829 104784 3732 3785 4981 18705 n34988 n35540 pi34988 pi35540 (by decide)
  have c35540 : Closed constant 35540 36103 := cell 35540 36103 243826 243829 104784 247262 247265 104941 3785 3834 5028 18852 n35540 n36103 pi35540 pi36103 (by decide)
  have c36103 : Closed constant 36103 36625 := cell 36103 36625 247262 247265 104941 250443 250446 105084 3834 3882 5075 19000 n36103 n36625 pi36103 pi36625 (by decide)
  have c36625 : Closed constant 36625 37137 := cell 36625 37137 250443 250446 105084 253560 253563 105223 3882 3935 5118 19137 n36625 n37137 pi36625 pi37137 (by decide)
  have c37137 : Closed constant 37137 37702 := cell 37137 37702 253560 253563 105223 256994 256997 105374 3935 3993 5161 19270 n37137 n37702 pi37137 pi37702 (by decide)
  have c37702 : Closed constant 37702 38322 := cell 37702 38322 256994 256997 105374 260756 260759 105537 3993 4045 5208 19417 n37702 n38322 pi37702 pi38322 (by decide)
  have c38322 : Closed constant 38322 38879 := cell 38322 38879 260756 260759 105537 264132 264135 105682 4045 4096 5258 19576 n38322 n38879 pi38322 pi38879 (by decide)
  have c38879 : Closed constant 38879 39426 := cell 38879 39426 264132 264135 105682 267442 267445 105821 4096 4150 5304 19717 n38879 n39426 pi38879 pi39426 (by decide)
  have c39426 : Closed constant 39426 40005 := cell 39426 40005 267442 267445 105821 270941 270944 105967 4150 4203 5348 19855 n39426 n40005 pi39426 pi40005 (by decide)
  exact ⟨pi40005,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c25127 c25508) (SchoenfeldBridge.join c25879 c26261)) (SchoenfeldBridge.join (SchoenfeldBridge.join c26664 c27038) (SchoenfeldBridge.join c27472 c27857))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c28283 c28679) (SchoenfeldBridge.join c29137 c29586)) (SchoenfeldBridge.join (SchoenfeldBridge.join c30046 c30434) (SchoenfeldBridge.join c30843 c31242)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c31672 c32104) (SchoenfeldBridge.join c32504 c32957)) (SchoenfeldBridge.join (SchoenfeldBridge.join c33422 c33918) (SchoenfeldBridge.join c34468 c34988))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c35540 c36103) (SchoenfeldBridge.join c36625 c37137)) (SchoenfeldBridge.join (SchoenfeldBridge.join c37702 c38322) (SchoenfeldBridge.join c38879 c39426)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step40005 : Step 40005 61910 4203 6223 := by
  intro pi40005
  have pi40575 : primeCount 40575 = 4252 := by
    have hd : countDiff 40005 570 = 49 := by decide +kernel
    exact (count_add 40005 570 (by decide)).trans (by rw [pi40005,hd])
  have pi41103 : primeCount 41103 = 4300 := by
    have hd : countDiff 40575 528 = 48 := by decide +kernel
    exact (count_add 40575 528 (by decide)).trans (by rw [pi40575,hd])
  have pi41620 : primeCount 41620 = 4353 := by
    have hd : countDiff 41103 517 = 53 := by decide +kernel
    exact (count_add 41103 517 (by decide)).trans (by rw [pi41103,hd])
  have pi42191 : primeCount 42191 = 4410 := by
    have hd : countDiff 41620 571 = 57 := by decide +kernel
    exact (count_add 41620 571 (by decide)).trans (by rw [pi41620,hd])
  have pi42806 : primeCount 42806 = 4476 := by
    have hd : countDiff 42191 615 = 66 := by decide +kernel
    exact (count_add 42191 615 (by decide)).trans (by rw [pi42191,hd])
  have pi43518 : primeCount 43518 = 4535 := by
    have hd : countDiff 42806 712 = 59 := by decide +kernel
    exact (count_add 42806 712 (by decide)).trans (by rw [pi42806,hd])
  have pi44158 : primeCount 44158 = 4595 := by
    have hd : countDiff 43518 640 = 60 := by decide +kernel
    exact (count_add 43518 640 (by decide)).trans (by rw [pi43518,hd])
  have pi44808 : primeCount 44808 = 4656 := by
    have hd : countDiff 44158 650 = 61 := by decide +kernel
    exact (count_add 44158 650 (by decide)).trans (by rw [pi44158,hd])
  have pi45470 : primeCount 45470 = 4714 := by
    have hd : countDiff 44808 662 = 58 := by decide +kernel
    exact (count_add 44808 662 (by decide)).trans (by rw [pi44808,hd])
  have pi46101 : primeCount 46101 = 4770 := by
    have hd : countDiff 45470 631 = 56 := by decide +kernel
    exact (count_add 45470 631 (by decide)).trans (by rw [pi45470,hd])
  have pi46711 : primeCount 46711 = 4827 := by
    have hd : countDiff 46101 610 = 57 := by decide +kernel
    exact (count_add 46101 610 (by decide)).trans (by rw [pi46101,hd])
  have pi47332 : primeCount 47332 = 4880 := by
    have hd : countDiff 46711 621 = 53 := by decide +kernel
    exact (count_add 46711 621 (by decide)).trans (by rw [pi46711,hd])
  have pi47911 : primeCount 47911 = 4937 := by
    have hd : countDiff 47332 579 = 57 := by decide +kernel
    exact (count_add 47332 579 (by decide)).trans (by rw [pi47332,hd])
  have pi48533 : primeCount 48533 = 4993 := by
    have hd : countDiff 47911 622 = 56 := by decide +kernel
    exact (count_add 47911 622 (by decide)).trans (by rw [pi47911,hd])
  have pi49145 : primeCount 49145 = 5051 := by
    have hd : countDiff 48533 612 = 58 := by decide +kernel
    exact (count_add 48533 612 (by decide)).trans (by rw [pi48533,hd])
  have pi49780 : primeCount 49780 = 5110 := by
    have hd : countDiff 49145 635 = 59 := by decide +kernel
    exact (count_add 49145 635 (by decide)).trans (by rw [pi49145,hd])
  have pi50426 : primeCount 50426 = 5175 := by
    have hd : countDiff 49780 646 = 65 := by decide +kernel
    exact (count_add 49780 646 (by decide)).trans (by rw [pi49780,hd])
  have pi51138 : primeCount 51138 = 5233 := by
    have hd : countDiff 50426 712 = 58 := by decide +kernel
    exact (count_add 50426 712 (by decide)).trans (by rw [pi50426,hd])
  have pi51776 : primeCount 51776 = 5297 := by
    have hd : countDiff 51138 638 = 64 := by decide +kernel
    exact (count_add 51138 638 (by decide)).trans (by rw [pi51138,hd])
  have pi52479 : primeCount 52479 = 5358 := by
    have hd : countDiff 51776 703 = 61 := by decide +kernel
    exact (count_add 51776 703 (by decide)).trans (by rw [pi51776,hd])
  have pi53151 : primeCount 53151 = 5423 := by
    have hd : countDiff 52479 672 = 65 := by decide +kernel
    exact (count_add 52479 672 (by decide)).trans (by rw [pi52479,hd])
  have pi53867 : primeCount 53867 = 5487 := by
    have hd : countDiff 53151 716 = 64 := by decide +kernel
    exact (count_add 53151 716 (by decide)).trans (by rw [pi53151,hd])
  have pi54573 : primeCount 54573 = 5553 := by
    have hd : countDiff 53867 706 = 66 := by decide +kernel
    exact (count_add 53867 706 (by decide)).trans (by rw [pi53867,hd])
  have pi55302 : primeCount 55302 = 5616 := by
    have hd : countDiff 54573 729 = 63 := by decide +kernel
    exact (count_add 54573 729 (by decide)).trans (by rw [pi54573,hd])
  have pi55999 : primeCount 55999 = 5683 := by
    have hd : countDiff 55302 697 = 67 := by decide +kernel
    exact (count_add 55302 697 (by decide)).trans (by rw [pi55302,hd])
  have pi56740 : primeCount 56740 = 5753 := by
    have hd : countDiff 55999 741 = 70 := by decide +kernel
    exact (count_add 55999 741 (by decide)).trans (by rw [pi55999,hd])
  have pi57516 : primeCount 57516 = 5828 := by
    have hd : countDiff 56740 776 = 75 := by decide +kernel
    exact (count_add 56740 776 (by decide)).trans (by rw [pi56740,hd])
  have pi58348 : primeCount 58348 = 5906 := by
    have hd : countDiff 57516 832 = 78 := by decide +kernel
    exact (count_add 57516 832 (by decide)).trans (by rw [pi57516,hd])
  have pi59214 : primeCount 59214 = 5987 := by
    have hd : countDiff 58348 866 = 81 := by decide +kernel
    exact (count_add 58348 866 (by decide)).trans (by rw [pi58348,hd])
  have pi60115 : primeCount 60115 = 6069 := by
    have hd : countDiff 59214 901 = 82 := by decide +kernel
    exact (count_add 59214 901 (by decide)).trans (by rw [pi59214,hd])
  have pi61028 : primeCount 61028 = 6148 := by
    have hd : countDiff 60115 913 = 79 := by decide +kernel
    exact (count_add 60115 913 (by decide)).trans (by rw [pi60115,hd])
  have pi61910 : primeCount 61910 = 6223 := by
    have hd : countDiff 61028 882 = 75 := by decide +kernel
    exact (count_add 61028 882 (by decide)).trans (by rw [pi61028,hd])
  have n40005 : Cert 40005 270941 270944 105967 := certify 40005 105967597210000000000000 105967597300000000000000 23605482630000000000000 23605482730000000000000 270941 270944 105967 (by decide +kernel)
  have n40575 : Cert 40575 274382 274385 106109 := certify 40575 106109073880000000000000 106109073970000000000000 23618824660000000000000 23618824760000000000000 274382 274385 106109 (by decide +kernel)
  have n41103 : Cert 41103 277564 277567 106238 := certify 41103 106238363860000000000000 106238363950000000000000 23631001880000000000000 23631001980000000000000 277564 277567 106238 (by decide +kernel)
  have n41620 : Cert 41620 280677 280680 106363 := certify 41620 106363360950000000000000 106363361040000000000000 23642760680000000000000 23642760780000000000000 280677 280680 106363 (by decide +kernel)
  have n42191 : Cert 42191 284111 284114 106499 := certify 42191 106499622030000000000000 106499622120000000000000 23655563390000000000000 23655563480000000000000 284111 284114 106499 (by decide +kernel)
  have n42806 : Cert 42806 287804 287807 106644 := certify 42806 106644335540000000000000 106644335630000000000000 23669142330000000000000 23669142430000000000000 287804 287807 106644 (by decide +kernel)
  have n43518 : Cert 43518 292073 292076 106809 := certify 43518 106809299200000000000000 106809299290000000000000 23684598960000000000000 23684599060000000000000 292073 292076 106809 (by decide +kernel)
  have n44158 : Cert 44158 295906 295909 106955 := certify 44158 106955293860000000000000 106955293950000000000000 23698258350000000000000 23698258450000000000000 295906 295909 106955 (by decide +kernel)
  have n44808 : Cert 44808 299793 299796 107101 := certify 44808 107101419690000000000000 107101419780000000000000 23711911360000000000000 23711911450000000000000 299793 299796 107101 (by decide +kernel)
  have n45470 : Cert 45470 303746 303749 107248 := certify 45470 107248080420000000000000 107248080510000000000000 23725595620000000000000 23725595720000000000000 303746 303749 107248 (by decide +kernel)
  have n46101 : Cert 46101 307509 307512 107385 := certify 46101 107385899160000000000000 107385899250000000000000 23738437830000000000000 23738437930000000000000 307509 307512 107385 (by decide +kernel)
  have n46711 : Cert 46711 311142 311145 107517 := certify 46711 107517349570000000000000 107517349660000000000000 23750671280000000000000 23750671380000000000000 311142 311145 107517 (by decide +kernel)
  have n47332 : Cert 47332 314836 314839 107649 := certify 47332 107649418740000000000000 107649418830000000000000 23762947270000000000000 23762947370000000000000 314836 314839 107649 (by decide +kernel)
  have n47911 : Cert 47911 318277 318280 107771 := certify 47911 107771003980000000000000 107771004070000000000000 23774235450000000000000 23774235550000000000000 318277 318280 107771 (by decide +kernel)
  have n48533 : Cert 48533 321968 321971 107899 := certify 48533 107899992530000000000000 107899992620000000000000 23786197060000000000000 23786197150000000000000 321968 321971 107899 (by decide +kernel)
  have n49145 : Cert 49145 325596 325599 108025 := certify 49145 108025303870000000000000 108025303960000000000000 23797803970000000000000 23797804070000000000000 325596 325599 108025 (by decide +kernel)
  have n49780 : Cert 49780 329356 329359 108153 := certify 49780 108153685710000000000000 108153685800000000000000 23809681340000000000000 23809681440000000000000 329356 329359 108153 (by decide +kernel)
  have n50426 : Cert 50426 333176 333179 108282 := certify 50426 108282621900000000000000 108282621990000000000000 23821595810000000000000 23821595910000000000000 333176 333179 108282 (by decide +kernel)
  have n51138 : Cert 51138 337382 337385 108422 := certify 51138 108422831350000000000000 108422831440000000000000 23834535910000000000000 23834536000000000000000 337382 337385 108422 (by decide +kernel)
  have n51776 : Cert 51776 341146 341149 108546 := certify 51776 108546819960000000000000 108546820050000000000000 23845965030000000000000 23845965130000000000000 341146 341149 108546 (by decide +kernel)
  have n52479 : Cert 52479 345288 345291 108681 := certify 52479 108681683640000000000000 108681683730000000000000 23858381790000000000000 23858381880000000000000 345288 345291 108681 (by decide +kernel)
  have n53151 : Cert 53151 349243 349246 108808 := certify 53151 108808921940000000000000 108808922030000000000000 23870082370000000000000 23870082470000000000000 349243 349246 108808 (by decide +kernel)
  have n53867 : Cert 53867 353452 353455 108942 := certify 53867 108942733200000000000000 108942733290000000000000 23882372630000000000000 23882372730000000000000 353452 353455 108942 (by decide +kernel)
  have n54573 : Cert 54573 357597 357600 109072 := certify 54573 109072945290000000000000 109072945380000000000000 23894317840000000000000 23894317940000000000000 357597 357600 109072 (by decide +kernel)
  have n55302 : Cert 55302 361872 361875 109205 := certify 55302 109205643490000000000000 109205643580000000000000 23906476450000000000000 23906476550000000000000 361872 361875 109205 (by decide +kernel)
  have n55999 : Cert 55999 365954 365957 109330 := certify 55999 109330891080000000000000 109330891170000000000000 23917938840000000000000 23917938940000000000000 365954 365957 109330 (by decide +kernel)
  have n56740 : Cert 56740 370289 370292 109462 := certify 56740 109462347040000000000000 109462347130000000000000 23929955300000000000000 23929955400000000000000 370289 370292 109462 (by decide +kernel)
  have n57516 : Cert 57516 374823 374826 109598 := certify 57516 109598184440000000000000 109598184530000000000000 23942357120000000000000 23942357210000000000000 374823 374826 109598 (by decide +kernel)
  have n58348 : Cert 58348 379679 379682 109741 := certify 58348 109741803570000000000000 109741803660000000000000 23955452690000000000000 23955452790000000000000 379679 379682 109741 (by decide +kernel)
  have n59214 : Cert 59214 384726 384729 109889 := certify 59214 109889132750000000000000 109889132840000000000000 23968868760000000000000 23968868860000000000000 384726 384729 109889 (by decide +kernel)
  have n60115 : Cert 60115 389970 389973 110040 := certify 60115 110040146690000000000000 110040146780000000000000 23982601720000000000000 23982601810000000000000 389970 389973 110040 (by decide +kernel)
  have n61028 : Cert 61028 395276 395279 110190 := certify 61028 110190880500000000000000 110190880590000000000000 23996290420000000000000 23996290520000000000000 395276 395279 110190 (by decide +kernel)
  have n61910 : Cert 61910 400395 400398 110334 := certify 61910 110334369920000000000000 110334370010000000000000 24009303840000000000000 24009303940000000000000 400395 400398 110334 (by decide +kernel)
  have c40005 : Closed constant 40005 40575 := cell 40005 40575 270941 270944 105967 274382 274385 106109 4203 4252 5394 20001 n40005 n40575 pi40005 pi40575 (by decide)
  have c40575 : Closed constant 40575 41103 := cell 40575 41103 274382 274385 106109 277564 277567 106238 4252 4300 5440 20143 n40575 n41103 pi40575 pi41103 (by decide)
  have c41103 : Closed constant 41103 41620 := cell 41103 41620 277564 277567 106238 280677 280680 106363 4300 4353 5482 20273 n41103 n41620 pi41103 pi41620 (by decide)
  have c41620 : Closed constant 41620 42191 := cell 41620 42191 280677 280680 106363 284111 284114 106499 4353 4410 5523 20400 n41620 n42191 pi41620 pi42191 (by decide)
  have c42191 : Closed constant 42191 42806 := cell 42191 42806 284111 284114 106499 287804 287807 106644 4410 4476 5568 20540 n42191 n42806 pi42191 pi42806 (by decide)
  have c42806 : Closed constant 42806 43518 := cell 42806 43518 287804 287807 106644 292073 292076 106809 4476 4535 5616 20689 n42806 n43518 pi42806 pi43518 (by decide)
  have c43518 : Closed constant 43518 44158 := cell 43518 44158 292073 292076 106809 295906 295909 106955 4535 4595 5671 20860 n43518 n44158 pi43518 pi44158 (by decide)
  have c44158 : Closed constant 44158 44808 := cell 44158 44808 295906 295909 106955 299793 299796 107101 4595 4656 5720 21013 n44158 n44808 pi44158 pi44808 (by decide)
  have c44808 : Closed constant 44808 45470 := cell 44808 45470 299793 299796 107101 303746 303749 107248 4656 4714 5770 21167 n44808 n45470 pi44808 pi45470 (by decide)
  have c45470 : Closed constant 45470 46101 := cell 45470 46101 303746 303749 107248 307509 307512 107385 4714 4770 5821 21323 n45470 n46101 pi45470 pi46101 (by decide)
  have c46101 : Closed constant 46101 46711 := cell 46101 46711 307509 307512 107385 311142 311145 107517 4770 4827 5868 21471 n46101 n46711 pi46101 pi46711 (by decide)
  have c46711 : Closed constant 46711 47332 := cell 46711 47332 311142 311145 107517 314836 314839 107649 4827 4880 5914 21612 n46711 n47332 pi46711 pi47332 (by decide)
  have c47332 : Closed constant 47332 47911 := cell 47332 47911 314836 314839 107649 318277 318280 107771 4880 4937 5961 21755 n47332 n47911 pi47332 pi47911 (by decide)
  have c47911 : Closed constant 47911 48533 := cell 47911 48533 318277 318280 107771 321968 321971 107899 4937 4993 6004 21888 n47911 n48533 pi47911 pi48533 (by decide)
  have c48533 : Closed constant 48533 49145 := cell 48533 49145 321968 321971 107899 325596 325599 108025 4993 5051 6050 22030 n48533 n49145 pi48533 pi49145 (by decide)
  have c49145 : Closed constant 49145 49780 := cell 49145 49780 325596 325599 108025 329356 329359 108153 5051 5110 6095 22168 n49145 n49780 pi49145 pi49780 (by decide)
  have c49780 : Closed constant 49780 50426 := cell 49780 50426 329356 329359 108153 333176 333179 108282 5110 5175 6142 22311 n49780 n50426 pi49780 pi50426 (by decide)
  have c50426 : Closed constant 50426 51138 := cell 50426 51138 333176 333179 108282 337382 337385 108422 5175 5233 6189 22455 n50426 n51138 pi50426 pi51138 (by decide)
  have c51138 : Closed constant 51138 51776 := cell 51138 51776 337382 337385 108422 341146 341149 108546 5233 5297 6240 22613 n51138 n51776 pi51138 pi51776 (by decide)
  have c51776 : Closed constant 51776 52479 := cell 51776 52479 341146 341149 108546 345288 345291 108681 5297 5358 6286 22754 n51776 n52479 pi51776 pi52479 (by decide)
  have c52479 : Closed constant 52479 53151 := cell 52479 53151 345288 345291 108681 349243 349246 108808 5358 5423 6337 22908 n52479 n53151 pi52479 pi53151 (by decide)
  have c53151 : Closed constant 53151 53867 := cell 53151 53867 349243 349246 108808 353452 353455 108942 5423 5487 6385 23054 n53151 n53867 pi53151 pi53867 (by decide)
  have c53867 : Closed constant 53867 54573 := cell 53867 54573 353452 353455 108942 357597 357600 109072 5487 5553 6436 23209 n53867 n54573 pi53867 pi54573 (by decide)
  have c54573 : Closed constant 54573 55302 := cell 54573 55302 357597 357600 109072 361872 361875 109205 5553 5616 6485 23360 n54573 n55302 pi54573 pi55302 (by decide)
  have c55302 : Closed constant 55302 55999 := cell 55302 55999 361872 361875 109205 365954 365957 109330 5616 5683 6536 23516 n55302 n55999 pi55302 pi55999 (by decide)
  have c55999 : Closed constant 55999 56740 := cell 55999 56740 365954 365957 109330 370289 370292 109462 5683 5753 6585 23664 n55999 n56740 pi55999 pi56740 (by decide)
  have c56740 : Closed constant 56740 57516 := cell 56740 57516 370289 370292 109462 374823 374826 109598 5753 5828 6636 23820 n56740 n57516 pi56740 pi57516 (by decide)
  have c57516 : Closed constant 57516 58348 := cell 57516 58348 374823 374826 109598 379679 379682 109741 5828 5906 6690 23982 n57516 n58348 pi57516 pi58348 (by decide)
  have c58348 : Closed constant 58348 59214 := cell 58348 59214 379679 379682 109741 384726 384729 109889 5906 5987 6747 24155 n58348 n59214 pi58348 pi59214 (by decide)
  have c59214 : Closed constant 59214 60115 := cell 59214 60115 384726 384729 109889 389970 389973 110040 5987 6069 6806 24333 n59214 n60115 pi59214 pi60115 (by decide)
  have c60115 : Closed constant 60115 61028 := cell 60115 61028 389970 389973 110040 395276 395279 110190 6069 6148 6867 24518 n60115 n61028 pi60115 pi61028 (by decide)
  have c61028 : Closed constant 61028 61910 := cell 61028 61910 395276 395279 110190 400395 400398 110334 6148 6223 6928 24703 n61028 n61910 pi61028 pi61910 (by decide)
  exact ⟨pi61910,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c40005 c40575) (SchoenfeldBridge.join c41103 c41620)) (SchoenfeldBridge.join (SchoenfeldBridge.join c42191 c42806) (SchoenfeldBridge.join c43518 c44158))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c44808 c45470) (SchoenfeldBridge.join c46101 c46711)) (SchoenfeldBridge.join (SchoenfeldBridge.join c47332 c47911) (SchoenfeldBridge.join c48533 c49145)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c49780 c50426) (SchoenfeldBridge.join c51138 c51776)) (SchoenfeldBridge.join (SchoenfeldBridge.join c52479 c53151) (SchoenfeldBridge.join c53867 c54573))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c55302 c55999) (SchoenfeldBridge.join c56740 c57516)) (SchoenfeldBridge.join (SchoenfeldBridge.join c58348 c59214) (SchoenfeldBridge.join c60115 c61028)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step61910 : Step 61910 91820 6223 8872 := by
  intro pi61910
  have pi62748 : primeCount 62748 = 6297 := by
    have hd : countDiff 61910 838 = 74 := by decide +kernel
    exact (count_add 61910 838 (by decide)).trans (by rw [pi61910,hd])
  have pi63576 : primeCount 63576 = 6370 := by
    have hd : countDiff 62748 828 = 73 := by decide +kernel
    exact (count_add 62748 828 (by decide)).trans (by rw [pi62748,hd])
  have pi64393 : primeCount 64393 = 6444 := by
    have hd : countDiff 63576 817 = 74 := by decide +kernel
    exact (count_add 63576 817 (by decide)).trans (by rw [pi63576,hd])
  have pi65222 : primeCount 65222 = 6517 := by
    have hd : countDiff 64393 829 = 73 := by decide +kernel
    exact (count_add 64393 829 (by decide)).trans (by rw [pi64393,hd])
  have pi66041 : primeCount 66041 = 6594 := by
    have hd : countDiff 65222 819 = 77 := by decide +kernel
    exact (count_add 65222 819 (by decide)).trans (by rw [pi65222,hd])
  have pi66906 : primeCount 66906 = 6666 := by
    have hd : countDiff 66041 865 = 72 := by decide +kernel
    exact (count_add 66041 865 (by decide)).trans (by rw [pi66041,hd])
  have pi67716 : primeCount 67716 = 6743 := by
    have hd : countDiff 66906 810 = 77 := by decide +kernel
    exact (count_add 66906 810 (by decide)).trans (by rw [pi66906,hd])
  have pi68582 : primeCount 68582 = 6819 := by
    have hd : countDiff 67716 866 = 76 := by decide +kernel
    exact (count_add 67716 866 (by decide)).trans (by rw [pi67716,hd])
  have pi69438 : primeCount 69438 = 6892 := by
    have hd : countDiff 68582 856 = 73 := by decide +kernel
    exact (count_add 68582 856 (by decide)).trans (by rw [pi68582,hd])
  have pi70262 : primeCount 70262 = 6964 := by
    have hd : countDiff 69438 824 = 72 := by decide +kernel
    exact (count_add 69438 824 (by decide)).trans (by rw [pi69438,hd])
  have pi71075 : primeCount 71075 = 7038 := by
    have hd : countDiff 70262 813 = 74 := by decide +kernel
    exact (count_add 70262 813 (by decide)).trans (by rw [pi70262,hd])
  have pi71911 : primeCount 71911 = 7118 := by
    have hd : countDiff 71075 836 = 80 := by decide +kernel
    exact (count_add 71075 836 (by decide)).trans (by rw [pi71075,hd])
  have pi72815 : primeCount 72815 = 7198 := by
    have hd : countDiff 71911 904 = 80 := by decide +kernel
    exact (count_add 71911 904 (by decide)).trans (by rw [pi71911,hd])
  have pi73721 : primeCount 73721 = 7280 := by
    have hd : countDiff 72815 906 = 82 := by decide +kernel
    exact (count_add 72815 906 (by decide)).trans (by rw [pi72815,hd])
  have pi74651 : primeCount 74651 = 7361 := by
    have hd : countDiff 73721 930 = 81 := by decide +kernel
    exact (count_add 73721 930 (by decide)).trans (by rw [pi73721,hd])
  have pi75570 : primeCount 75570 = 7444 := by
    have hd : countDiff 74651 919 = 83 := by decide +kernel
    exact (count_add 74651 919 (by decide)).trans (by rw [pi74651,hd])
  have pi76513 : primeCount 76513 = 7527 := by
    have hd : countDiff 75570 943 = 83 := by decide +kernel
    exact (count_add 75570 943 (by decide)).trans (by rw [pi75570,hd])
  have pi77457 : primeCount 77457 = 7608 := by
    have hd : countDiff 76513 944 = 81 := by decide +kernel
    exact (count_add 76513 944 (by decide)).trans (by rw [pi76513,hd])
  have pi78380 : primeCount 78380 = 7694 := by
    have hd : countDiff 77457 923 = 86 := by decide +kernel
    exact (count_add 77457 923 (by decide)).trans (by rw [pi77457,hd])
  have pi79359 : primeCount 79359 = 7777 := by
    have hd : countDiff 78380 979 = 83 := by decide +kernel
    exact (count_add 78380 979 (by decide)).trans (by rw [pi78380,hd])
  have pi80306 : primeCount 80306 = 7863 := by
    have hd : countDiff 79359 947 = 86 := by decide +kernel
    exact (count_add 79359 947 (by decide)).trans (by rw [pi79359,hd])
  have pi81288 : primeCount 81288 = 7954 := by
    have hd : countDiff 80306 982 = 91 := by decide +kernel
    exact (count_add 80306 982 (by decide)).trans (by rw [pi80306,hd])
  have pi82312 : primeCount 82312 = 8049 := by
    have hd : countDiff 81288 1024 = 95 := by decide +kernel
    exact (count_add 81288 1024 (by decide)).trans (by rw [pi81288,hd])
  have pi82328 : primeCount 82328 = 8049 := by
    have hd : countDiff 82312 16 = 0 := by decide +kernel
    exact (count_add 82312 16 (by decide)).trans (by rw [pi82312,hd])
  have pi83352 : primeCount 83352 = 8136 := by
    have hd : countDiff 82328 1024 = 87 := by decide +kernel
    exact (count_add 82328 1024 (by decide)).trans (by rw [pi82328,hd])
  have pi83415 : primeCount 83415 = 8142 := by
    have hd : countDiff 83352 63 = 6 := by decide +kernel
    exact (count_add 83352 63 (by decide)).trans (by rw [pi83352,hd])
  have pi84439 : primeCount 84439 = 8230 := by
    have hd : countDiff 83415 1024 = 88 := by decide +kernel
    exact (count_add 83415 1024 (by decide)).trans (by rw [pi83415,hd])
  have pi84480 : primeCount 84480 = 8235 := by
    have hd : countDiff 84439 41 = 5 := by decide +kernel
    exact (count_add 84439 41 (by decide)).trans (by rw [pi84439,hd])
  have pi85504 : primeCount 85504 = 8321 := by
    have hd : countDiff 84480 1024 = 86 := by decide +kernel
    exact (count_add 84480 1024 (by decide)).trans (by rw [pi84480,hd])
  have pi85547 : primeCount 85547 = 8325 := by
    have hd : countDiff 85504 43 = 4 := by decide +kernel
    exact (count_add 85504 43 (by decide)).trans (by rw [pi85504,hd])
  have pi86571 : primeCount 86571 = 8417 := by
    have hd : countDiff 85547 1024 = 92 := by decide +kernel
    exact (count_add 85547 1024 (by decide)).trans (by rw [pi85547,hd])
  have pi86581 : primeCount 86581 = 8419 := by
    have hd : countDiff 86571 10 = 2 := by decide +kernel
    exact (count_add 86571 10 (by decide)).trans (by rw [pi86571,hd])
  have pi87605 : primeCount 87605 = 8505 := by
    have hd : countDiff 86581 1024 = 86 := by decide +kernel
    exact (count_add 86581 1024 (by decide)).trans (by rw [pi86581,hd])
  have pi87660 : primeCount 87660 = 8512 := by
    have hd : countDiff 87605 55 = 7 := by decide +kernel
    exact (count_add 87605 55 (by decide)).trans (by rw [pi87605,hd])
  have pi88684 : primeCount 88684 = 8591 := by
    have hd : countDiff 87660 1024 = 79 := by decide +kernel
    exact (count_add 87660 1024 (by decide)).trans (by rw [pi87660,hd])
  have pi88731 : primeCount 88731 = 8593 := by
    have hd : countDiff 88684 47 = 2 := by decide +kernel
    exact (count_add 88684 47 (by decide)).trans (by rw [pi88684,hd])
  have pi89665 : primeCount 89665 = 8684 := by
    have hd : countDiff 88731 934 = 91 := by decide +kernel
    exact (count_add 88731 934 (by decide)).trans (by rw [pi88731,hd])
  have pi90689 : primeCount 90689 = 8777 := by
    have hd : countDiff 89665 1024 = 93 := by decide +kernel
    exact (count_add 89665 1024 (by decide)).trans (by rw [pi89665,hd])
  have pi90713 : primeCount 90713 = 8780 := by
    have hd : countDiff 90689 24 = 3 := by decide +kernel
    exact (count_add 90689 24 (by decide)).trans (by rw [pi90689,hd])
  have pi91737 : primeCount 91737 = 8864 := by
    have hd : countDiff 90713 1024 = 84 := by decide +kernel
    exact (count_add 90713 1024 (by decide)).trans (by rw [pi90713,hd])
  have pi91820 : primeCount 91820 = 8872 := by
    have hd : countDiff 91737 83 = 8 := by decide +kernel
    exact (count_add 91737 83 (by decide)).trans (by rw [pi91737,hd])
  have n61910 : Cert 61910 400395 400398 110334 := certify 61910 110334369920000000000000 110334370010000000000000 24009303840000000000000 24009303940000000000000 400395 400398 110334 (by decide +kernel)
  have n62748 : Cert 62748 405253 405256 110468 := certify 62748 110468819790000000000000 110468819880000000000000 24021482100000000000000 24021482200000000000000 405253 405256 110468 (by decide +kernel)
  have n63576 : Cert 63576 410047 410050 110599 := certify 63576 110599913150000000000000 110599913240000000000000 24033342060000000000000 24033342160000000000000 410047 410050 110599 (by decide +kernel)
  have n64393 : Cert 64393 414772 414775 110727 := certify 64393 110727602060000000000000 110727602150000000000000 24044880520000000000000 24044880620000000000000 414772 414775 110727 (by decide +kernel)
  have n65222 : Cert 65222 419561 419564 110855 := certify 65222 110855521100000000000000 110855521190000000000000 24056426440000000000000 24056426540000000000000 419561 419564 110855 (by decide +kernel)
  have n66041 : Cert 66041 424287 424290 110980 := certify 66041 110980310360000000000000 110980310450000000000000 24067677040000000000000 24067677140000000000000 424287 424290 110980 (by decide +kernel)
  have n66906 : Cert 66906 429272 429275 111110 := certify 66906 111110439240000000000000 111110439330000000000000 24079395570000000000000 24079395670000000000000 429272 429275 111110 (by decide +kernel)
  have n67716 : Cert 67716 433935 433938 111230 := certify 67716 111230777630000000000000 111230777720000000000000 24090220230000000000000 24090220330000000000000 433935 433938 111230 (by decide +kernel)
  have n68582 : Cert 68582 438915 438918 111357 := certify 68582 111357853840000000000000 111357853930000000000000 24101638270000000000000 24101638360000000000000 438915 438918 111357 (by decide +kernel)
  have n69438 : Cert 69438 443832 443835 111481 := certify 69438 111481895430000000000000 111481895520000000000000 24112771070000000000000 24112771170000000000000 443832 443835 111481 (by decide +kernel)
  have n70262 : Cert 70262 448560 448563 111599 := certify 70262 111599863870000000000000 111599863960000000000000 24123347330000000000000 24123347420000000000000 448560 448563 111599 (by decide +kernel)
  have n71075 : Cert 71075 453220 453223 111714 := certify 71075 111714909320000000000000 111714909410000000000000 24133650760000000000000 24133650860000000000000 453220 453223 111714 (by decide +kernel)
  have n71911 : Cert 71911 458007 458010 111831 := certify 71911 111831845180000000000000 111831845270000000000000 24144112630000000000000 24144112730000000000000 458007 458010 111831 (by decide +kernel)
  have n72815 : Cert 72815 463177 463180 111956 := certify 72815 111956772520000000000000 111956772610000000000000 24155277400000000000000 24155277490000000000000 463177 463180 111956 (by decide +kernel)
  have n73721 : Cert 73721 468354 468357 112080 := certify 73721 112080429720000000000000 112080429810000000000000 24166316390000000000000 24166316480000000000000 468354 468357 112080 (by decide +kernel)
  have n74651 : Cert 74651 473661 473664 112205 := certify 74651 112205791940000000000000 112205792030000000000000 24177495160000000000000 24177495260000000000000 473661 473664 112205 (by decide +kernel)
  have n75570 : Cert 75570 478900 478903 112328 := certify 75570 112328146540000000000000 112328146630000000000000 24188393700000000000000 24188393800000000000000 478900 478903 112328 (by decide +kernel)
  have n76513 : Cert 76513 484270 484273 112452 := certify 76513 112452159360000000000000 112452159450000000000000 24199427840000000000000 24199427930000000000000 484270 484273 112452 (by decide +kernel)
  have n77457 : Cert 77457 489640 489643 112574 := certify 77457 112574782180000000000000 112574782270000000000000 24210326340000000000000 24210326440000000000000 489640 489643 112574 (by decide +kernel)
  have n78380 : Cert 78380 494884 494887 112693 := certify 78380 112693240670000000000000 112693240760000000000000 24220843450000000000000 24220843550000000000000 494884 494887 112693 (by decide +kernel)
  have n79359 : Cert 79359 500441 500444 112817 := certify 79359 112817371370000000000000 112817371460000000000000 24231852310000000000000 24231852410000000000000 500441 500444 112817 (by decide +kernel)
  have n80306 : Cert 80306 505811 505814 112935 := certify 80306 112935996120000000000000 112935996210000000000000 24242361550000000000000 24242361650000000000000 505811 505814 112935 (by decide +kernel)
  have n81288 : Cert 81288 511372 511375 113057 := certify 81288 113057536790000000000000 113057536880000000000000 24253117670000000000000 24253117770000000000000 511372 511375 113057 (by decide +kernel)
  have n82328 : Cert 82328 517256 517259 113184 := certify 82328 113184665430000000000000 113184665520000000000000 24264355950000000000000 24264356040000000000000 517256 517259 113184 (by decide +kernel)
  have n83415 : Cert 83415 523399 523402 113315 := certify 83415 113315834240000000000000 113315834330000000000000 24275938160000000000000 24275938260000000000000 523399 523402 113315 (by decide +kernel)
  have n84480 : Cert 84480 529411 529414 113442 := certify 84480 113442700940000000000000 113442701030000000000000 24287127740000000000000 24287127840000000000000 529411 529414 113442 (by decide +kernel)
  have n85547 : Cert 85547 535427 535430 113568 := certify 85547 113568212070000000000000 113568212160000000000000 24298185460000000000000 24298185560000000000000 535427 535430 113568 (by decide +kernel)
  have n86581 : Cert 86581 541251 541254 113688 := certify 86581 113688356660000000000000 113688356750000000000000 24308758940000000000000 24308759040000000000000 541251 541254 113688 (by decide +kernel)
  have n87660 : Cert 87660 547322 547325 113812 := certify 87660 113812209690000000000000 113812209780000000000000 24319647090000000000000 24319647190000000000000 547322 547325 113812 (by decide +kernel)
  have n88731 : Cert 88731 553341 553344 113933 := certify 88731 113933645950000000000000 113933646040000000000000 24330311280000000000000 24330311380000000000000 553341 553344 113933 (by decide +kernel)
  have n89665 : Cert 89665 558585 558588 114038 := certify 89665 114038357780000000000000 114038357870000000000000 24339497660000000000000 24339497760000000000000 558585 558588 114038 (by decide +kernel)
  have n90713 : Cert 90713 564464 564467 114154 := certify 90713 114154559510000000000000 114154559600000000000000 24349682180000000000000 24349682280000000000000 564464 564467 114154 (by decide +kernel)
  have n91820 : Cert 91820 570667 570670 114275 := certify 91820 114275854130000000000000 114275854220000000000000 24360302010000000000000 24360302110000000000000 570667 570670 114275 (by decide +kernel)
  have c61910 : Closed constant 61910 62748 := cell 61910 62748 400395 400398 110334 405253 405256 110468 6223 6297 6987 24881 n61910 n62748 pi61910 pi62748 (by decide)
  have c62748 : Closed constant 62748 63576 := cell 62748 63576 405253 405256 110468 410047 410050 110599 6297 6370 7043 25049 n62748 n63576 pi62748 pi63576 (by decide)
  have c63576 : Closed constant 63576 64393 := cell 63576 64393 410047 410050 110599 414772 414775 110727 6370 6444 7098 25214 n63576 n64393 pi63576 pi64393 (by decide)
  have c64393 : Closed constant 64393 65222 := cell 64393 65222 414772 414775 110727 419561 419564 110855 6444 6517 7151 25375 n64393 n65222 pi64393 pi65222 (by decide)
  have c65222 : Closed constant 65222 66041 := cell 65222 66041 419561 419564 110855 424287 424290 110980 6517 6594 7206 25538 n65222 n66041 pi65222 pi66041 (by decide)
  have c66041 : Closed constant 66041 66906 := cell 66041 66906 424287 424290 110980 429272 429275 111110 6594 6666 7259 25698 n66041 n66906 pi66041 pi66906 (by decide)
  have c66906 : Closed constant 66906 67716 := cell 66906 67716 429272 429275 111110 433935 433938 111230 6666 6743 7315 25866 n66906 n67716 pi66906 pi67716 (by decide)
  have c67716 : Closed constant 67716 68582 := cell 67716 68582 433935 433938 111230 438915 438918 111357 6743 6819 7367 26022 n67716 n68582 pi67716 pi68582 (by decide)
  have c68582 : Closed constant 68582 69438 := cell 68582 69438 438915 438918 111357 443832 443835 111481 6819 6892 7423 26188 n68582 n69438 pi68582 pi69438 (by decide)
  have c69438 : Closed constant 69438 70262 := cell 69438 70262 443832 443835 111481 448560 448563 111599 6892 6964 7477 26351 n69438 n70262 pi69438 pi70262 (by decide)
  have c70262 : Closed constant 70262 71075 := cell 70262 71075 448560 448563 111599 453220 453223 111714 6964 7038 7529 26506 n70262 n71075 pi70262 pi71075 (by decide)
  have c71075 : Closed constant 71075 71911 := cell 71075 71911 453220 453223 111714 458007 458010 111831 7038 7118 7580 26659 n71075 n71911 pi71075 pi71911 (by decide)
  have c71911 : Closed constant 71911 72815 := cell 71911 72815 458007 458010 111831 463177 463180 111956 7118 7198 7633 26816 n71911 n72815 pi71911 pi72815 (by decide)
  have c72815 : Closed constant 72815 73721 := cell 72815 73721 463177 463180 111956 468354 468357 112080 7198 7280 7689 26984 n72815 n73721 pi72815 pi73721 (by decide)
  have c73721 : Closed constant 73721 74651 := cell 73721 74651 468354 468357 112080 473661 473664 112205 7280 7361 7746 27151 n73721 n74651 pi73721 pi74651 (by decide)
  have c74651 : Closed constant 74651 75570 := cell 74651 75570 473661 473664 112205 478900 478903 112328 7361 7444 7803 27322 n74651 n75570 pi74651 pi75570 (by decide)
  have c75570 : Closed constant 75570 76513 := cell 75570 76513 478900 478903 112328 484270 484273 112452 7444 7527 7859 27489 n75570 n76513 pi75570 pi76513 (by decide)
  have c76513 : Closed constant 76513 77457 := cell 76513 77457 484270 484273 112452 489640 489643 112574 7527 7608 7917 27660 n76513 n77457 pi76513 pi77457 (by decide)
  have c77457 : Closed constant 77457 78380 := cell 77457 78380 489640 489643 112574 494884 494887 112693 7608 7694 7975 27831 n77457 n78380 pi77457 pi78380 (by decide)
  have c78380 : Closed constant 78380 79359 := cell 78380 79359 494884 494887 112693 500441 500444 112817 7694 7777 8030 27996 n78380 n79359 pi78380 pi79359 (by decide)
  have c79359 : Closed constant 79359 80306 := cell 79359 80306 500441 500444 112817 505811 505814 112935 7777 7863 8089 28170 n79359 n80306 pi79359 pi80306 (by decide)
  have c80306 : Closed constant 80306 81288 := cell 80306 81288 505811 505814 112935 511372 511375 113057 7863 7954 8146 28338 n80306 n81288 pi80306 pi81288 (by decide)
  have c81288 : Closed constant 81288 82328 := cell 81288 82328 511372 511375 113057 517256 517259 113184 7954 8049 8204 28511 n81288 n82328 pi81288 pi82328 (by decide)
  have c82328 : Closed constant 82328 83415 := cell 82328 83415 517256 517259 113184 523399 523402 113315 8049 8142 8266 28692 n82328 n83415 pi82328 pi83415 (by decide)
  have c83415 : Closed constant 83415 84480 := cell 83415 84480 523399 523402 113315 529411 529414 113442 8142 8235 8330 28881 n83415 n84480 pi83415 pi84480 (by decide)
  have c84480 : Closed constant 84480 85547 := cell 84480 85547 529411 529414 113442 535427 535430 113568 8235 8325 8392 29065 n84480 n85547 pi84480 pi85547 (by decide)
  have c85547 : Closed constant 85547 86581 := cell 85547 86581 535427 535430 113568 541251 541254 113688 8325 8419 8455 29248 n85547 n86581 pi85547 pi86581 (by decide)
  have c86581 : Closed constant 86581 87660 := cell 86581 87660 541251 541254 113688 547322 547325 113812 8419 8512 8514 29424 n86581 n87660 pi86581 pi87660 (by decide)
  have c87660 : Closed constant 87660 88731 := cell 87660 88731 547322 547325 113812 553341 553344 113933 8512 8593 8577 29607 n87660 n88731 pi87660 pi88731 (by decide)
  have c88731 : Closed constant 88731 89665 := cell 88731 89665 553341 553344 113933 558585 558588 114038 8593 8684 8638 29787 n88731 n89665 pi88731 pi89665 (by decide)
  have c89665 : Closed constant 89665 90713 := cell 89665 90713 558585 558588 114038 564464 564467 114154 8684 8780 8692 29944 n89665 n90713 pi89665 pi90713 (by decide)
  have c90713 : Closed constant 90713 91820 := cell 90713 91820 564464 564467 114154 570667 570670 114275 8780 8872 8751 30118 n90713 n91820 pi90713 pi91820 (by decide)
  exact ⟨pi91820,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c61910 c62748) (SchoenfeldBridge.join c63576 c64393)) (SchoenfeldBridge.join (SchoenfeldBridge.join c65222 c66041) (SchoenfeldBridge.join c66906 c67716))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c68582 c69438) (SchoenfeldBridge.join c70262 c71075)) (SchoenfeldBridge.join (SchoenfeldBridge.join c71911 c72815) (SchoenfeldBridge.join c73721 c74651)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c75570 c76513) (SchoenfeldBridge.join c77457 c78380)) (SchoenfeldBridge.join (SchoenfeldBridge.join c79359 c80306) (SchoenfeldBridge.join c81288 c82328))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c83415 c84480) (SchoenfeldBridge.join c85547 c86581)) (SchoenfeldBridge.join (SchoenfeldBridge.join c87660 c88731) (SchoenfeldBridge.join c89665 c90713)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step91820 : Step 91820 132528 8872 12370 := by
  intro pi91820
  have pi92844 : primeCount 92844 = 8969 := by
    have hd : countDiff 91820 1024 = 97 := by decide +kernel
    exact (count_add 91820 1024 (by decide)).trans (by rw [pi91820,hd])
  have pi92883 : primeCount 92883 = 8974 := by
    have hd : countDiff 92844 39 = 5 := by decide +kernel
    exact (count_add 92844 39 (by decide)).trans (by rw [pi92844,hd])
  have pi93907 : primeCount 93907 = 9059 := by
    have hd : countDiff 92883 1024 = 85 := by decide +kernel
    exact (count_add 92883 1024 (by decide)).trans (by rw [pi92883,hd])
  have pi94061 : primeCount 94061 = 9075 := by
    have hd : countDiff 93907 154 = 16 := by decide +kernel
    exact (count_add 93907 154 (by decide)).trans (by rw [pi93907,hd])
  have pi95085 : primeCount 95085 = 9164 := by
    have hd : countDiff 94061 1024 = 89 := by decide +kernel
    exact (count_add 94061 1024 (by decide)).trans (by rw [pi94061,hd])
  have pi95230 : primeCount 95230 = 9179 := by
    have hd : countDiff 95085 145 = 15 := by decide +kernel
    exact (count_add 95085 145 (by decide)).trans (by rw [pi95085,hd])
  have pi96254 : primeCount 96254 = 9271 := by
    have hd : countDiff 95230 1024 = 92 := by decide +kernel
    exact (count_add 95230 1024 (by decide)).trans (by rw [pi95230,hd])
  have pi96435 : primeCount 96435 = 9286 := by
    have hd : countDiff 96254 181 = 15 := by decide +kernel
    exact (count_add 96254 181 (by decide)).trans (by rw [pi96254,hd])
  have pi97459 : primeCount 97459 = 9373 := by
    have hd : countDiff 96435 1024 = 87 := by decide +kernel
    exact (count_add 96435 1024 (by decide)).trans (by rw [pi96435,hd])
  have pi97675 : primeCount 97675 = 9392 := by
    have hd : countDiff 97459 216 = 19 := by decide +kernel
    exact (count_add 97459 216 (by decide)).trans (by rw [pi97459,hd])
  have pi98699 : primeCount 98699 = 9474 := by
    have hd : countDiff 97675 1024 = 82 := by decide +kernel
    exact (count_add 97675 1024 (by decide)).trans (by rw [pi97675,hd])
  have pi98906 : primeCount 98906 = 9494 := by
    have hd : countDiff 98699 207 = 20 := by decide +kernel
    exact (count_add 98699 207 (by decide)).trans (by rw [pi98699,hd])
  have pi99930 : primeCount 99930 = 9588 := by
    have hd : countDiff 98906 1024 = 94 := by decide +kernel
    exact (count_add 98906 1024 (by decide)).trans (by rw [pi98906,hd])
  have pi100092 : primeCount 100092 = 9598 := by
    have hd : countDiff 99930 162 = 10 := by decide +kernel
    exact (count_add 99930 162 (by decide)).trans (by rw [pi99930,hd])
  have pi101116 : primeCount 101116 = 9683 := by
    have hd : countDiff 100092 1024 = 85 := by decide +kernel
    exact (count_add 100092 1024 (by decide)).trans (by rw [pi100092,hd])
  have pi101302 : primeCount 101302 = 9702 := by
    have hd : countDiff 101116 186 = 19 := by decide +kernel
    exact (count_add 101116 186 (by decide)).trans (by rw [pi101116,hd])
  have pi102326 : primeCount 102326 = 9800 := by
    have hd : countDiff 101302 1024 = 98 := by decide +kernel
    exact (count_add 101302 1024 (by decide)).trans (by rw [pi101302,hd])
  have pi102513 : primeCount 102513 = 9815 := by
    have hd : countDiff 102326 187 = 15 := by decide +kernel
    exact (count_add 102326 187 (by decide)).trans (by rw [pi102326,hd])
  have pi103537 : primeCount 103537 = 9892 := by
    have hd : countDiff 102513 1024 = 77 := by decide +kernel
    exact (count_add 102513 1024 (by decide)).trans (by rw [pi102513,hd])
  have pi103829 : primeCount 103829 = 9916 := by
    have hd : countDiff 103537 292 = 24 := by decide +kernel
    exact (count_add 103537 292 (by decide)).trans (by rw [pi103537,hd])
  have pi104853 : primeCount 104853 = 10012 := by
    have hd : countDiff 103829 1024 = 96 := by decide +kernel
    exact (count_add 103829 1024 (by decide)).trans (by rw [pi103829,hd])
  have pi105009 : primeCount 105009 = 10024 := by
    have hd : countDiff 104853 156 = 12 := by decide +kernel
    exact (count_add 104853 156 (by decide)).trans (by rw [pi104853,hd])
  have pi106033 : primeCount 106033 = 10110 := by
    have hd : countDiff 105009 1024 = 86 := by decide +kernel
    exact (count_add 105009 1024 (by decide)).trans (by rw [pi105009,hd])
  have pi106270 : primeCount 106270 = 10126 := by
    have hd : countDiff 106033 237 = 16 := by decide +kernel
    exact (count_add 106033 237 (by decide)).trans (by rw [pi106033,hd])
  have pi107294 : primeCount 107294 = 10222 := by
    have hd : countDiff 106270 1024 = 96 := by decide +kernel
    exact (count_add 106270 1024 (by decide)).trans (by rw [pi106270,hd])
  have pi107463 : primeCount 107463 = 10232 := by
    have hd : countDiff 107294 169 = 10 := by decide +kernel
    exact (count_add 107294 169 (by decide)).trans (by rw [pi107294,hd])
  have pi108487 : primeCount 108487 = 10317 := by
    have hd : countDiff 107463 1024 = 85 := by decide +kernel
    exact (count_add 107463 1024 (by decide)).trans (by rw [pi107463,hd])
  have pi108703 : primeCount 108703 = 10333 := by
    have hd : countDiff 108487 216 = 16 := by decide +kernel
    exact (count_add 108487 216 (by decide)).trans (by rw [pi108487,hd])
  have pi109727 : primeCount 109727 = 10429 := by
    have hd : countDiff 108703 1024 = 96 := by decide +kernel
    exact (count_add 108703 1024 (by decide)).trans (by rw [pi108703,hd])
  have pi109887 : primeCount 109887 = 10444 := by
    have hd : countDiff 109727 160 = 15 := by decide +kernel
    exact (count_add 109727 160 (by decide)).trans (by rw [pi109727,hd])
  have pi110911 : primeCount 110911 = 10525 := by
    have hd : countDiff 109887 1024 = 81 := by decide +kernel
    exact (count_add 109887 1024 (by decide)).trans (by rw [pi109887,hd])
  have pi111187 : primeCount 111187 = 10550 := by
    have hd : countDiff 110911 276 = 25 := by decide +kernel
    exact (count_add 110911 276 (by decide)).trans (by rw [pi110911,hd])
  have pi112211 : primeCount 112211 = 10637 := by
    have hd : countDiff 111187 1024 = 87 := by decide +kernel
    exact (count_add 111187 1024 (by decide)).trans (by rw [pi111187,hd])
  have pi112431 : primeCount 112431 = 10660 := by
    have hd : countDiff 112211 220 = 23 := by decide +kernel
    exact (count_add 112211 220 (by decide)).trans (by rw [pi112211,hd])
  have pi113455 : primeCount 113455 = 10747 := by
    have hd : countDiff 112431 1024 = 87 := by decide +kernel
    exact (count_add 112431 1024 (by decide)).trans (by rw [pi112431,hd])
  have pi113723 : primeCount 113723 = 10765 := by
    have hd : countDiff 113455 268 = 18 := by decide +kernel
    exact (count_add 113455 268 (by decide)).trans (by rw [pi113455,hd])
  have pi114747 : primeCount 114747 = 10850 := by
    have hd : countDiff 113723 1024 = 85 := by decide +kernel
    exact (count_add 113723 1024 (by decide)).trans (by rw [pi113723,hd])
  have pi114958 : primeCount 114958 = 10868 := by
    have hd : countDiff 114747 211 = 18 := by decide +kernel
    exact (count_add 114747 211 (by decide)).trans (by rw [pi114747,hd])
  have pi115982 : primeCount 115982 = 10963 := by
    have hd : countDiff 114958 1024 = 95 := by decide +kernel
    exact (count_add 114958 1024 (by decide)).trans (by rw [pi114958,hd])
  have pi116170 : primeCount 116170 = 10977 := by
    have hd : countDiff 115982 188 = 14 := by decide +kernel
    exact (count_add 115982 188 (by decide)).trans (by rw [pi115982,hd])
  have pi117194 : primeCount 117194 = 11061 := by
    have hd : countDiff 116170 1024 = 84 := by decide +kernel
    exact (count_add 116170 1024 (by decide)).trans (by rw [pi116170,hd])
  have pi117454 : primeCount 117454 = 11084 := by
    have hd : countDiff 117194 260 = 23 := by decide +kernel
    exact (count_add 117194 260 (by decide)).trans (by rw [pi117194,hd])
  have pi118478 : primeCount 118478 = 11173 := by
    have hd : countDiff 117454 1024 = 89 := by decide +kernel
    exact (count_add 117454 1024 (by decide)).trans (by rw [pi117454,hd])
  have pi118715 : primeCount 118715 = 11191 := by
    have hd : countDiff 118478 237 = 18 := by decide +kernel
    exact (count_add 118478 237 (by decide)).trans (by rw [pi118478,hd])
  have pi119739 : primeCount 119739 = 11276 := by
    have hd : countDiff 118715 1024 = 85 := by decide +kernel
    exact (count_add 118715 1024 (by decide)).trans (by rw [pi118715,hd])
  have pi119978 : primeCount 119978 = 11298 := by
    have hd : countDiff 119739 239 = 22 := by decide +kernel
    exact (count_add 119739 239 (by decide)).trans (by rw [pi119739,hd])
  have pi121002 : primeCount 121002 = 11390 := by
    have hd : countDiff 119978 1024 = 92 := by decide +kernel
    exact (count_add 119978 1024 (by decide)).trans (by rw [pi119978,hd])
  have pi121241 : primeCount 121241 = 11408 := by
    have hd : countDiff 121002 239 = 18 := by decide +kernel
    exact (count_add 121002 239 (by decide)).trans (by rw [pi121002,hd])
  have pi122265 : primeCount 122265 = 11501 := by
    have hd : countDiff 121241 1024 = 93 := by decide +kernel
    exact (count_add 121241 1024 (by decide)).trans (by rw [pi121241,hd])
  have pi122541 : primeCount 122541 = 11527 := by
    have hd : countDiff 122265 276 = 26 := by decide +kernel
    exact (count_add 122265 276 (by decide)).trans (by rw [pi122265,hd])
  have pi123565 : primeCount 123565 = 11612 := by
    have hd : countDiff 122541 1024 = 85 := by decide +kernel
    exact (count_add 122541 1024 (by decide)).trans (by rw [pi122541,hd])
  have pi123948 : primeCount 123948 = 11645 := by
    have hd : countDiff 123565 383 = 33 := by decide +kernel
    exact (count_add 123565 383 (by decide)).trans (by rw [pi123565,hd])
  have pi124972 : primeCount 124972 = 11730 := by
    have hd : countDiff 123948 1024 = 85 := by decide +kernel
    exact (count_add 123948 1024 (by decide)).trans (by rw [pi123948,hd])
  have pi125345 : primeCount 125345 = 11764 := by
    have hd : countDiff 124972 373 = 34 := by decide +kernel
    exact (count_add 124972 373 (by decide)).trans (by rw [pi124972,hd])
  have pi126369 : primeCount 126369 = 11853 := by
    have hd : countDiff 125345 1024 = 89 := by decide +kernel
    exact (count_add 125345 1024 (by decide)).trans (by rw [pi125345,hd])
  have pi126755 : primeCount 126755 = 11885 := by
    have hd : countDiff 126369 386 = 32 := by decide +kernel
    exact (count_add 126369 386 (by decide)).trans (by rw [pi126369,hd])
  have pi127779 : primeCount 127779 = 11969 := by
    have hd : countDiff 126755 1024 = 84 := by decide +kernel
    exact (count_add 126755 1024 (by decide)).trans (by rw [pi126755,hd])
  have pi128191 : primeCount 128191 = 12000 := by
    have hd : countDiff 127779 412 = 31 := by decide +kernel
    exact (count_add 127779 412 (by decide)).trans (by rw [pi127779,hd])
  have pi129215 : primeCount 129215 = 12094 := by
    have hd : countDiff 128191 1024 = 94 := by decide +kernel
    exact (count_add 128191 1024 (by decide)).trans (by rw [pi128191,hd])
  have pi129557 : primeCount 129557 = 12127 := by
    have hd : countDiff 129215 342 = 33 := by decide +kernel
    exact (count_add 129215 342 (by decide)).trans (by rw [pi129215,hd])
  have pi130581 : primeCount 130581 = 12212 := by
    have hd : countDiff 129557 1024 = 85 := by decide +kernel
    exact (count_add 129557 1024 (by decide)).trans (by rw [pi129557,hd])
  have pi131065 : primeCount 131065 = 12250 := by
    have hd : countDiff 130581 484 = 38 := by decide +kernel
    exact (count_add 130581 484 (by decide)).trans (by rw [pi130581,hd])
  have pi132089 : primeCount 132089 = 12333 := by
    have hd : countDiff 131065 1024 = 83 := by decide +kernel
    exact (count_add 131065 1024 (by decide)).trans (by rw [pi131065,hd])
  have pi132528 : primeCount 132528 = 12370 := by
    have hd : countDiff 132089 439 = 37 := by decide +kernel
    exact (count_add 132089 439 (by decide)).trans (by rw [pi132089,hd])
  have n91820 : Cert 91820 570667 570670 114275 := certify 91820 114275854130000000000000 114275854220000000000000 24360302010000000000000 24360302110000000000000 570667 570670 114275 (by decide +kernel)
  have n92883 : Cert 92883 576617 576620 114390 := certify 92883 114390959110000000000000 114390959200000000000000 24370369500000000000000 24370369590000000000000 576617 576620 114390 (by decide +kernel)
  have n94061 : Cert 94061 583204 583207 114516 := certify 94061 114516987820000000000000 114516987910000000000000 24381380800000000000000 24381380900000000000000 583204 583207 114516 (by decide +kernel)
  have n95230 : Cert 95230 589734 589737 114640 := certify 95230 114640502930000000000000 114640503020000000000000 24392160730000000000000 24392160830000000000000 589734 589737 114640 (by decide +kernel)
  have n96435 : Cert 96435 596457 596460 114766 := certify 96435 114766244810000000000000 114766244900000000000000 24403123080000000000000 24403123180000000000000 596457 596460 114766 (by decide +kernel)
  have n97675 : Cert 97675 603369 603372 114894 := certify 97675 114894009150000000000000 114894009240000000000000 24414249460000000000000 24414249560000000000000 603369 603372 114894 (by decide +kernel)
  have n98906 : Cert 98906 610222 610225 115019 := certify 98906 115019251790000000000000 115019251880000000000000 24425144240000000000000 24425144340000000000000 610222 610225 115019 (by decide +kernel)
  have n100092 : Cert 100092 616818 616821 115138 := certify 100092 115138450380000000000000 115138450470000000000000 24435502230000000000000 24435502330000000000000 616818 616821 115138 (by decide +kernel)
  have n101302 : Cert 101302 623540 623543 115258 := certify 101302 115258614290000000000000 115258614380000000000000 24445933260000000000000 24445933360000000000000 623540 623543 115258 (by decide +kernel)
  have n102513 : Cert 102513 630261 630264 115377 := certify 102513 115377448940000000000000 115377449030000000000000 24456238210000000000000 24456238310000000000000 630261 630264 115377 (by decide +kernel)
  have n103829 : Cert 103829 637557 637560 115505 := certify 103829 115505005900000000000000 115505005990000000000000 24467287730000000000000 24467287820000000000000 637557 637560 115505 (by decide +kernel)
  have n105009 : Cert 105009 644092 644095 115618 := certify 105009 115618013350000000000000 115618013440000000000000 24477066710000000000000 24477066810000000000000 644092 644095 115618 (by decide +kernel)
  have n106270 : Cert 106270 651068 651071 115737 := certify 106270 115737383000000000000000 115737383090000000000000 24487385870000000000000 24487385970000000000000 651068 651071 115737 (by decide +kernel)
  have n107463 : Cert 107463 657662 657665 115849 := certify 107463 115849018770000000000000 115849018860000000000000 24497026840000000000000 24497026930000000000000 657662 657665 115849 (by decide +kernel)
  have n108703 : Cert 108703 664509 664512 115963 := certify 108703 115963746670000000000000 115963746760000000000000 24506925160000000000000 24506925260000000000000 664509 664512 115963 (by decide +kernel)
  have n109887 : Cert 109887 671040 671043 116072 := certify 109887 116072078400000000000000 116072078490000000000000 24516262660000000000000 24516262760000000000000 671040 671043 116072 (by decide +kernel)
  have n111187 : Cert 111187 678205 678208 116189 := certify 111187 116189687430000000000000 116189687520000000000000 24526389950000000000000 24526390040000000000000 678205 678208 116189 (by decide +kernel)
  have n112431 : Cert 112431 685054 685057 116300 := certify 112431 116300949750000000000000 116300949840000000000000 24535961280000000000000 24535961380000000000000 685054 685057 116300 (by decide +kernel)
  have n113723 : Cert 113723 692160 692163 116415 := certify 113723 116415209420000000000000 116415209510000000000000 24545780940000000000000 24545781040000000000000 692160 692163 116415 (by decide +kernel)
  have n114958 : Cert 114958 698946 698949 116523 := certify 114958 116523221190000000000000 116523221280000000000000 24555054790000000000000 24555054890000000000000 698946 698949 116523 (by decide +kernel)
  have n116170 : Cert 116170 705600 705603 116628 := certify 116170 116628099100000000000000 116628099190000000000000 24564051350000000000000 24564051440000000000000 705600 705603 116628 (by decide +kernel)
  have n117454 : Cert 117454 712643 712646 116738 := certify 117454 116738020420000000000000 116738020510000000000000 24573471850000000000000 24573471950000000000000 712643 712646 116738 (by decide +kernel)
  have n118715 : Cert 118715 719553 719556 116844 := certify 118715 116844809370000000000000 116844809460000000000000 24582615410000000000000 24582615510000000000000 719553 719556 116844 (by decide +kernel)
  have n119978 : Cert 119978 726468 726471 116950 := certify 119978 116950636670000000000000 116950636760000000000000 24591668390000000000000 24591668490000000000000 726468 726471 116950 (by decide +kernel)
  have n121241 : Cert 121241 733376 733379 117055 := certify 121241 117055355750000000000000 117055355840000000000000 24600618510000000000000 24600618610000000000000 733376 733379 117055 (by decide +kernel)
  have n122541 : Cert 122541 740481 740484 117162 := certify 122541 117162009420000000000000 117162009510000000000000 24609725750000000000000 24609725850000000000000 740481 740484 117162 (by decide +kernel)
  have n123948 : Cert 123948 748163 748166 117276 := certify 123948 117276173970000000000000 117276174060000000000000 24619465170000000000000 24619465270000000000000 748163 748166 117276 (by decide +kernel)
  have n125345 : Cert 125345 755783 755786 117388 := certify 125345 117388252100000000000000 117388252190000000000000 24629017380000000000000 24629017470000000000000 755783 755786 117388 (by decide +kernel)
  have n126755 : Cert 126755 763467 763470 117500 := certify 126755 117500113640000000000000 117500113730000000000000 24638542030000000000000 24638542130000000000000 763467 763470 117500 (by decide +kernel)
  have n128191 : Cert 128191 771284 771287 117612 := certify 128191 117612766140000000000000 117612766230000000000000 24648124880000000000000 24648124970000000000000 771284 771287 117612 (by decide +kernel)
  have n129557 : Cert 129557 778714 778717 117718 := certify 129557 117718762130000000000000 117718762220000000000000 24657133100000000000000 24657133200000000000000 778714 778717 117718 (by decide +kernel)
  have n131065 : Cert 131065 786909 786912 117834 := certify 131065 117834486580000000000000 117834486670000000000000 24666958860000000000000 24666958960000000000000 786909 786912 117834 (by decide +kernel)
  have n132528 : Cert 132528 794851 794854 117945 := certify 132528 117945492180000000000000 117945492270000000000000 24676374900000000000000 24676374990000000000000 794851 794854 117945 (by decide +kernel)
  have c91820 : Closed constant 91820 92883 := cell 91820 92883 570667 570670 114275 576617 576620 114390 8872 8974 8814 30301 n91820 n92883 pi91820 pi92883 (by decide)
  have c92883 : Closed constant 92883 94061 := cell 92883 94061 576617 576620 114390 583204 583207 114516 8974 9075 8873 30476 n92883 n94061 pi92883 pi94061 (by decide)
  have c94061 : Closed constant 94061 95230 := cell 94061 95230 583204 583207 114516 589734 589737 114640 9075 9179 8939 30669 n94061 n95230 pi94061 pi95230 (by decide)
  have c95230 : Closed constant 95230 96435 := cell 95230 96435 589734 589737 114640 596457 596460 114766 9179 9286 9004 30859 n95230 n96435 pi95230 pi96435 (by decide)
  have c96435 : Closed constant 96435 97675 := cell 96435 97675 596457 596460 114766 603369 603372 114894 9286 9392 9071 31053 n96435 n97675 pi96435 pi97675 (by decide)
  have c97675 : Closed constant 97675 98906 := cell 97675 98906 603369 603372 114894 610222 610225 115019 9392 9494 9139 31252 n97675 n98906 pi97675 pi98906 (by decide)
  have c98906 : Closed constant 98906 100092 := cell 98906 100092 610222 610225 115019 616818 616821 115138 9494 9598 9207 31449 n98906 n100092 pi98906 pi100092 (by decide)
  have c100092 : Closed constant 100092 101302 := cell 100092 101302 616818 616821 115138 623540 623543 115258 9598 9702 9272 31637 n100092 n101302 pi100092 pi101302 (by decide)
  have c101302 : Closed constant 101302 102513 := cell 101302 102513 623540 623543 115258 630261 630264 115377 9702 9815 9337 31827 n101302 n102513 pi101302 pi102513 (by decide)
  have c102513 : Closed constant 102513 103829 := cell 102513 103829 630261 630264 115377 637557 637560 115505 9815 9916 9402 32017 n102513 n103829 pi102513 pi103829 (by decide)
  have c103829 : Closed constant 103829 105009 := cell 103829 105009 637557 637560 115505 644092 644095 115618 9916 10024 9473 32222 n103829 n105009 pi103829 pi105009 (by decide)
  have c105009 : Closed constant 105009 106270 := cell 105009 106270 644092 644095 115618 651068 651071 115737 10024 10126 9536 32405 n105009 n106270 pi105009 pi106270 (by decide)
  have c106270 : Closed constant 106270 107463 := cell 106270 107463 651068 651071 115737 657662 657665 115849 10126 10232 9603 32599 n106270 n107463 pi106270 pi107463 (by decide)
  have c107463 : Closed constant 107463 108703 := cell 107463 108703 657662 657665 115849 664509 664512 115963 10232 10333 9666 32781 n107463 n108703 pi107463 pi108703 (by decide)
  have c108703 : Closed constant 108703 109887 := cell 108703 109887 664509 664512 115963 671040 671043 116072 10333 10444 9732 32970 n108703 n109887 pi108703 pi109887 (by decide)
  have c109887 : Closed constant 109887 111187 := cell 109887 111187 671040 671043 116072 678205 678208 116189 10444 10550 9794 33149 n109887 n111187 pi109887 pi111187 (by decide)
  have c111187 : Closed constant 111187 112431 := cell 111187 112431 678205 678208 116189 685054 685057 116300 10550 10660 9861 33344 n111187 n112431 pi111187 pi112431 (by decide)
  have c112431 : Closed constant 112431 113723 := cell 112431 113723 685054 685057 116300 692160 692163 116415 10660 10765 9926 33530 n112431 n113723 pi112431 pi113723 (by decide)
  have c113723 : Closed constant 113723 114958 := cell 113723 114958 692160 692163 116415 698946 698949 116523 10765 10868 9992 33722 n113723 n114958 pi113723 pi114958 (by decide)
  have c114958 : Closed constant 114958 116170 := cell 114958 116170 698946 698949 116523 705600 705603 116628 10868 10977 10056 33905 n114958 n116170 pi114958 pi116170 (by decide)
  have c116170 : Closed constant 116170 117454 := cell 116170 117454 705600 705603 116628 712643 712646 116738 10977 11084 10118 34083 n116170 n117454 pi116170 pi117454 (by decide)
  have c117454 : Closed constant 117454 118715 := cell 117454 118715 712643 712646 116738 719553 719556 116844 11084 11191 10183 34271 n117454 n118715 pi117454 pi118715 (by decide)
  have c118715 : Closed constant 118715 119978 := cell 118715 119978 719553 719556 116844 726468 726471 116950 11191 11298 10247 34455 n118715 n119978 pi118715 pi119978 (by decide)
  have c119978 : Closed constant 119978 121241 := cell 119978 121241 726468 726471 116950 733376 733379 117055 11298 11408 10311 34637 n119978 n121241 pi119978 pi121241 (by decide)
  have c121241 : Closed constant 121241 122541 := cell 121241 122541 733376 733379 117055 740481 740484 117162 11408 11527 10374 34819 n121241 n122541 pi121241 pi122541 (by decide)
  have c122541 : Closed constant 122541 123948 := cell 122541 123948 740481 740484 117162 748163 748166 117276 11527 11645 10439 35005 n122541 n123948 pi122541 pi123948 (by decide)
  have c123948 : Closed constant 123948 125345 := cell 123948 125345 748163 748166 117276 755783 755786 117388 11645 11764 10509 35206 n123948 n125345 pi123948 pi125345 (by decide)
  have c125345 : Closed constant 125345 126755 := cell 125345 126755 755783 755786 117388 763467 763470 117500 11764 11885 10578 35404 n125345 n126755 pi125345 pi126755 (by decide)
  have c126755 : Closed constant 126755 128191 := cell 126755 128191 763467 763470 117500 771284 771287 117612 11885 12000 10648 35602 n126755 n128191 pi126755 pi128191 (by decide)
  have c128191 : Closed constant 128191 129557 := cell 128191 129557 771284 771287 117612 778714 778717 117718 12000 12127 10718 35803 n128191 n129557 pi128191 pi129557 (by decide)
  have c129557 : Closed constant 129557 131065 := cell 129557 131065 778714 778717 117718 786909 786912 117834 12127 12250 10785 35994 n129557 n131065 pi129557 pi131065 (by decide)
  have c131065 : Closed constant 131065 132528 := cell 131065 132528 786909 786912 117834 794851 794854 117945 12250 12370 10858 36202 n131065 n132528 pi131065 pi132528 (by decide)
  exact ⟨pi132528,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c91820 c92883) (SchoenfeldBridge.join c94061 c95230)) (SchoenfeldBridge.join (SchoenfeldBridge.join c96435 c97675) (SchoenfeldBridge.join c98906 c100092))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c101302 c102513) (SchoenfeldBridge.join c103829 c105009)) (SchoenfeldBridge.join (SchoenfeldBridge.join c106270 c107463) (SchoenfeldBridge.join c108703 c109887)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c111187 c112431) (SchoenfeldBridge.join c113723 c114958)) (SchoenfeldBridge.join (SchoenfeldBridge.join c116170 c117454) (SchoenfeldBridge.join c118715 c119978))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c121241 c122541) (SchoenfeldBridge.join c123948 c125345)) (SchoenfeldBridge.join (SchoenfeldBridge.join c126755 c128191) (SchoenfeldBridge.join c129557 c131065)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step132528 : Step 132528 185476 12370 16783 := by
  intro pi132528
  have pi133552 : primeCount 133552 = 12461 := by
    have hd : countDiff 132528 1024 = 91 := by decide +kernel
    exact (count_add 132528 1024 (by decide)).trans (by rw [pi132528,hd])
  have pi133957 : primeCount 133957 = 12490 := by
    have hd : countDiff 133552 405 = 29 := by decide +kernel
    exact (count_add 133552 405 (by decide)).trans (by rw [pi133552,hd])
  have pi134981 : primeCount 134981 = 12574 := by
    have hd : countDiff 133957 1024 = 84 := by decide +kernel
    exact (count_add 133957 1024 (by decide)).trans (by rw [pi133957,hd])
  have pi135387 : primeCount 135387 = 12609 := by
    have hd : countDiff 134981 406 = 35 := by decide +kernel
    exact (count_add 134981 406 (by decide)).trans (by rw [pi134981,hd])
  have pi136411 : primeCount 136411 = 12704 := by
    have hd : countDiff 135387 1024 = 95 := by decide +kernel
    exact (count_add 135387 1024 (by decide)).trans (by rw [pi135387,hd])
  have pi136807 : primeCount 136807 = 12741 := by
    have hd : countDiff 136411 396 = 37 := by decide +kernel
    exact (count_add 136411 396 (by decide)).trans (by rw [pi136411,hd])
  have pi137831 : primeCount 137831 = 12827 := by
    have hd : countDiff 136807 1024 = 86 := by decide +kernel
    exact (count_add 136807 1024 (by decide)).trans (by rw [pi136807,hd])
  have pi138381 : primeCount 138381 = 12873 := by
    have hd : countDiff 137831 550 = 46 := by decide +kernel
    exact (count_add 137831 550 (by decide)).trans (by rw [pi137831,hd])
  have pi139405 : primeCount 139405 = 12958 := by
    have hd : countDiff 138381 1024 = 85 := by decide +kernel
    exact (count_add 138381 1024 (by decide)).trans (by rw [pi138381,hd])
  have pi139958 : primeCount 139958 = 13004 := by
    have hd : countDiff 139405 553 = 46 := by decide +kernel
    exact (count_add 139405 553 (by decide)).trans (by rw [pi139405,hd])
  have pi140982 : primeCount 140982 = 13095 := by
    have hd : countDiff 139958 1024 = 91 := by decide +kernel
    exact (count_add 139958 1024 (by decide)).trans (by rw [pi139958,hd])
  have pi141525 : primeCount 141525 = 13140 := by
    have hd : countDiff 140982 543 = 45 := by decide +kernel
    exact (count_add 140982 543 (by decide)).trans (by rw [pi140982,hd])
  have pi142549 : primeCount 142549 = 13227 := by
    have hd : countDiff 141525 1024 = 87 := by decide +kernel
    exact (count_add 141525 1024 (by decide)).trans (by rw [pi141525,hd])
  have pi143152 : primeCount 143152 = 13274 := by
    have hd : countDiff 142549 603 = 47 := by decide +kernel
    exact (count_add 142549 603 (by decide)).trans (by rw [pi142549,hd])
  have pi144176 : primeCount 144176 = 13356 := by
    have hd : countDiff 143152 1024 = 82 := by decide +kernel
    exact (count_add 143152 1024 (by decide)).trans (by rw [pi143152,hd])
  have pi144758 : primeCount 144758 = 13403 := by
    have hd : countDiff 144176 582 = 47 := by decide +kernel
    exact (count_add 144176 582 (by decide)).trans (by rw [pi144176,hd])
  have pi145782 : primeCount 145782 = 13490 := by
    have hd : countDiff 144758 1024 = 87 := by decide +kernel
    exact (count_add 144758 1024 (by decide)).trans (by rw [pi144758,hd])
  have pi146306 : primeCount 146306 = 13534 := by
    have hd : countDiff 145782 524 = 44 := by decide +kernel
    exact (count_add 145782 524 (by decide)).trans (by rw [pi145782,hd])
  have pi147330 : primeCount 147330 = 13619 := by
    have hd : countDiff 146306 1024 = 85 := by decide +kernel
    exact (count_add 146306 1024 (by decide)).trans (by rw [pi146306,hd])
  have pi147878 : primeCount 147878 = 13668 := by
    have hd : countDiff 147330 548 = 49 := by decide +kernel
    exact (count_add 147330 548 (by decide)).trans (by rw [pi147330,hd])
  have pi148902 : primeCount 148902 = 13747 := by
    have hd : countDiff 147878 1024 = 79 := by decide +kernel
    exact (count_add 147878 1024 (by decide)).trans (by rw [pi147878,hd])
  have pi149487 : primeCount 149487 = 13803 := by
    have hd : countDiff 148902 585 = 56 := by decide +kernel
    exact (count_add 148902 585 (by decide)).trans (by rw [pi148902,hd])
  have pi150511 : primeCount 150511 = 13892 := by
    have hd : countDiff 149487 1024 = 89 := by decide +kernel
    exact (count_add 149487 1024 (by decide)).trans (by rw [pi149487,hd])
  have pi151110 : primeCount 151110 = 13941 := by
    have hd : countDiff 150511 599 = 49 := by decide +kernel
    exact (count_add 150511 599 (by decide)).trans (by rw [pi150511,hd])
  have pi152134 : primeCount 152134 = 14036 := by
    have hd : countDiff 151110 1024 = 95 := by decide +kernel
    exact (count_add 151110 1024 (by decide)).trans (by rw [pi151110,hd])
  have pi152770 : primeCount 152770 = 14087 := by
    have hd : countDiff 152134 636 = 51 := by decide +kernel
    exact (count_add 152134 636 (by decide)).trans (by rw [pi152134,hd])
  have pi153794 : primeCount 153794 = 14173 := by
    have hd : countDiff 152770 1024 = 86 := by decide +kernel
    exact (count_add 152770 1024 (by decide)).trans (by rw [pi152770,hd])
  have pi154528 : primeCount 154528 = 14233 := by
    have hd : countDiff 153794 734 = 60 := by decide +kernel
    exact (count_add 153794 734 (by decide)).trans (by rw [pi153794,hd])
  have pi155552 : primeCount 155552 = 14318 := by
    have hd : countDiff 154528 1024 = 85 := by decide +kernel
    exact (count_add 154528 1024 (by decide)).trans (by rw [pi154528,hd])
  have pi156288 : primeCount 156288 = 14380 := by
    have hd : countDiff 155552 736 = 62 := by decide +kernel
    exact (count_add 155552 736 (by decide)).trans (by rw [pi155552,hd])
  have pi157312 : primeCount 157312 = 14468 := by
    have hd : countDiff 156288 1024 = 88 := by decide +kernel
    exact (count_add 156288 1024 (by decide)).trans (by rw [pi156288,hd])
  have pi158062 : primeCount 158062 = 14526 := by
    have hd : countDiff 157312 750 = 58 := by decide +kernel
    exact (count_add 157312 750 (by decide)).trans (by rw [pi157312,hd])
  have pi159086 : primeCount 159086 = 14604 := by
    have hd : countDiff 158062 1024 = 78 := by decide +kernel
    exact (count_add 158062 1024 (by decide)).trans (by rw [pi158062,hd])
  have pi159825 : primeCount 159825 = 14671 := by
    have hd : countDiff 159086 739 = 67 := by decide +kernel
    exact (count_add 159086 739 (by decide)).trans (by rw [pi159086,hd])
  have pi160849 : primeCount 160849 = 14757 := by
    have hd : countDiff 159825 1024 = 86 := by decide +kernel
    exact (count_add 159825 1024 (by decide)).trans (by rw [pi159825,hd])
  have pi161578 : primeCount 161578 = 14816 := by
    have hd : countDiff 160849 729 = 59 := by decide +kernel
    exact (count_add 160849 729 (by decide)).trans (by rw [pi160849,hd])
  have pi162602 : primeCount 162602 = 14895 := by
    have hd : countDiff 161578 1024 = 79 := by decide +kernel
    exact (count_add 161578 1024 (by decide)).trans (by rw [pi161578,hd])
  have pi163332 : primeCount 163332 = 14959 := by
    have hd : countDiff 162602 730 = 64 := by decide +kernel
    exact (count_add 162602 730 (by decide)).trans (by rw [pi162602,hd])
  have pi164356 : primeCount 164356 = 15045 := by
    have hd : countDiff 163332 1024 = 86 := by decide +kernel
    exact (count_add 163332 1024 (by decide)).trans (by rw [pi163332,hd])
  have pi165064 : primeCount 165064 = 15099 := by
    have hd : countDiff 164356 708 = 54 := by decide +kernel
    exact (count_add 164356 708 (by decide)).trans (by rw [pi164356,hd])
  have pi166088 : primeCount 166088 = 15180 := by
    have hd : countDiff 165064 1024 = 81 := by decide +kernel
    exact (count_add 165064 1024 (by decide)).trans (by rw [pi165064,hd])
  have pi166761 : primeCount 166761 = 15233 := by
    have hd : countDiff 166088 673 = 53 := by decide +kernel
    exact (count_add 166088 673 (by decide)).trans (by rw [pi166088,hd])
  have pi167785 : primeCount 167785 = 15323 := by
    have hd : countDiff 166761 1024 = 90 := by decide +kernel
    exact (count_add 166761 1024 (by decide)).trans (by rw [pi166761,hd])
  have pi168387 : primeCount 168387 = 15365 := by
    have hd : countDiff 167785 602 = 42 := by decide +kernel
    exact (count_add 167785 602 (by decide)).trans (by rw [pi167785,hd])
  have pi169411 : primeCount 169411 = 15447 := by
    have hd : countDiff 168387 1024 = 82 := by decide +kernel
    exact (count_add 168387 1024 (by decide)).trans (by rw [pi168387,hd])
  have pi169990 : primeCount 169990 = 15496 := by
    have hd : countDiff 169411 579 = 49 := by decide +kernel
    exact (count_add 169411 579 (by decide)).trans (by rw [pi169411,hd])
  have pi171014 : primeCount 171014 = 15585 := by
    have hd : countDiff 169990 1024 = 89 := by decide +kernel
    exact (count_add 169990 1024 (by decide)).trans (by rw [pi169990,hd])
  have pi171581 : primeCount 171581 = 15630 := by
    have hd : countDiff 171014 567 = 45 := by decide +kernel
    exact (count_add 171014 567 (by decide)).trans (by rw [pi171014,hd])
  have pi172605 : primeCount 172605 = 15720 := by
    have hd : countDiff 171581 1024 = 90 := by decide +kernel
    exact (count_add 171581 1024 (by decide)).trans (by rw [pi171581,hd])
  have pi173210 : primeCount 173210 = 15771 := by
    have hd : countDiff 172605 605 = 51 := by decide +kernel
    exact (count_add 172605 605 (by decide)).trans (by rw [pi172605,hd])
  have pi174234 : primeCount 174234 = 15853 := by
    have hd : countDiff 173210 1024 = 82 := by decide +kernel
    exact (count_add 173210 1024 (by decide)).trans (by rw [pi173210,hd])
  have pi174924 : primeCount 174924 = 15910 := by
    have hd : countDiff 174234 690 = 57 := by decide +kernel
    exact (count_add 174234 690 (by decide)).trans (by rw [pi174234,hd])
  have pi175948 : primeCount 175948 = 15985 := by
    have hd : countDiff 174924 1024 = 75 := by decide +kernel
    exact (count_add 174924 1024 (by decide)).trans (by rw [pi174924,hd])
  have pi176617 : primeCount 176617 = 16055 := by
    have hd : countDiff 175948 669 = 70 := by decide +kernel
    exact (count_add 175948 669 (by decide)).trans (by rw [pi175948,hd])
  have pi177641 : primeCount 177641 = 16131 := by
    have hd : countDiff 176617 1024 = 76 := by decide +kernel
    exact (count_add 176617 1024 (by decide)).trans (by rw [pi176617,hd])
  have pi178383 : primeCount 178383 = 16190 := by
    have hd : countDiff 177641 742 = 59 := by decide +kernel
    exact (count_add 177641 742 (by decide)).trans (by rw [pi177641,hd])
  have pi179407 : primeCount 179407 = 16283 := by
    have hd : countDiff 178383 1024 = 93 := by decide +kernel
    exact (count_add 178383 1024 (by decide)).trans (by rw [pi178383,hd])
  have pi180030 : primeCount 180030 = 16345 := by
    have hd : countDiff 179407 623 = 62 := by decide +kernel
    exact (count_add 179407 623 (by decide)).trans (by rw [pi179407,hd])
  have pi181054 : primeCount 181054 = 16418 := by
    have hd : countDiff 180030 1024 = 73 := by decide +kernel
    exact (count_add 180030 1024 (by decide)).trans (by rw [pi180030,hd])
  have pi181920 : primeCount 181920 = 16485 := by
    have hd : countDiff 181054 866 = 67 := by decide +kernel
    exact (count_add 181054 866 (by decide)).trans (by rw [pi181054,hd])
  have pi182944 : primeCount 182944 = 16578 := by
    have hd : countDiff 181920 1024 = 93 := by decide +kernel
    exact (count_add 181920 1024 (by decide)).trans (by rw [pi181920,hd])
  have pi183632 : primeCount 183632 = 16636 := by
    have hd : countDiff 182944 688 = 58 := by decide +kernel
    exact (count_add 182944 688 (by decide)).trans (by rw [pi182944,hd])
  have pi184656 : primeCount 184656 = 16718 := by
    have hd : countDiff 183632 1024 = 82 := by decide +kernel
    exact (count_add 183632 1024 (by decide)).trans (by rw [pi183632,hd])
  have pi185476 : primeCount 185476 = 16783 := by
    have hd : countDiff 184656 820 = 65 := by decide +kernel
    exact (count_add 184656 820 (by decide)).trans (by rw [pi184656,hd])
  have n132528 : Cert 132528 794851 794854 117945 := certify 132528 117945492180000000000000 117945492270000000000000 24676374900000000000000 24676374990000000000000 794851 794854 117945 (by decide +kernel)
  have n133957 : Cert 133957 802602 802605 118052 := certify 133957 118052741270000000000000 118052741360000000000000 24685463870000000000000 24685463970000000000000 802602 802605 118052 (by decide +kernel)
  have n135387 : Cert 135387 810351 810354 118158 := certify 135387 118158926190000000000000 118158926280000000000000 24694454530000000000000 24694454630000000000000 810351 810354 118158 (by decide +kernel)
  have n136807 : Cert 136807 818039 818042 118263 := certify 136807 118263264480000000000000 118263264570000000000000 24703280970000000000000 24703281070000000000000 818039 818042 118263 (by decide +kernel)
  have n138381 : Cert 138381 826552 826555 118377 := certify 138381 118377660250000000000000 118377660340000000000000 24712949270000000000000 24712949370000000000000 826552 826555 118377 (by decide +kernel)
  have n139958 : Cert 139958 835074 835077 118490 := certify 139958 118490976520000000000000 118490976610000000000000 24722517130000000000000 24722517220000000000000 835074 835077 118490 (by decide +kernel)
  have n141525 : Cert 141525 843534 843537 118602 := certify 141525 118602316540000000000000 118602316630000000000000 24731909210000000000000 24731909310000000000000 843534 843537 118602 (by decide +kernel)
  have n143152 : Cert 143152 852309 852312 118716 := certify 143152 118716622770000000000000 118716622860000000000000 24741542350000000000000 24741542440000000000000 852309 852312 118716 (by decide +kernel)
  have n144758 : Cert 144758 860963 860966 118828 := certify 144758 118828186570000000000000 118828186660000000000000 24750935420000000000000 24750935520000000000000 860963 860966 118828 (by decide +kernel)
  have n146306 : Cert 146306 869297 869300 118934 := certify 146306 118934555930000000000000 118934556020000000000000 24759882940000000000000 24759883040000000000000 869297 869300 118934 (by decide +kernel)
  have n147878 : Cert 147878 877752 877755 119041 := certify 147878 119041428840000000000000 119041428930000000000000 24768864770000000000000 24768864860000000000000 877752 877755 119041 (by decide +kernel)
  have n149487 : Cert 149487 886399 886402 119149 := certify 149487 119149647070000000000000 119149647160000000000000 24777951440000000000000 24777951540000000000000 886399 886402 119149 (by decide +kernel)
  have n151110 : Cert 151110 895113 895116 119257 := certify 151110 119257633230000000000000 119257633320000000000000 24787010410000000000000 24787010500000000000000 895113 895116 119257 (by decide +kernel)
  have n152770 : Cert 152770 904017 904020 119366 := certify 152770 119366887970000000000000 119366888060000000000000 24796167450000000000000 24796167550000000000000 904017 904020 119366 (by decide +kernel)
  have n154528 : Cert 154528 913438 913441 119481 := certify 154528 119481305840000000000000 119481305930000000000000 24805748250000000000000 24805748350000000000000 913438 913441 119481 (by decide +kernel)
  have n156288 : Cert 156288 922861 922864 119594 := certify 156288 119594557340000000000000 119594557430000000000000 24815222360000000000000 24815222460000000000000 922861 922864 119594 (by decide +kernel)
  have n158062 : Cert 158062 932350 932353 119707 := certify 158062 119707426360000000000000 119707426450000000000000 24824655550000000000000 24824655640000000000000 932350 932353 119707 (by decide +kernel)
  have n159825 : Cert 159825 941771 941774 119818 := certify 159825 119818347410000000000000 119818347500000000000000 24833917270000000000000 24833917370000000000000 941771 941774 119818 (by decide +kernel)
  have n161578 : Cert 161578 951130 951133 119927 := certify 161578 119927432730000000000000 119927432820000000000000 24843017350000000000000 24843017450000000000000 951130 951133 119927 (by decide +kernel)
  have n163332 : Cert 163332 960487 960490 120035 := certify 163332 120035402140000000000000 120035402230000000000000 24852016200000000000000 24852016290000000000000 960487 960490 120035 (by decide +kernel)
  have n165064 : Cert 165064 969717 969720 120140 := certify 165064 120140885520000000000000 120140885610000000000000 24860800030000000000000 24860800120000000000000 969717 969720 120140 (by decide +kernel)
  have n166761 : Cert 166761 978753 978756 120243 := certify 166761 120243169240000000000000 120243169330000000000000 24869310050000000000000 24869310150000000000000 978753 978756 120243 (by decide +kernel)
  have n168387 : Cert 168387 987404 987407 120340 := certify 168387 120340201760000000000000 120340201850000000000000 24877376490000000000000 24877376590000000000000 987404 987407 120340 (by decide +kernel)
  have n169990 : Cert 169990 995926 995929 120434 := certify 169990 120434948860000000000000 120434948950000000000000 24885246660000000000000 24885246760000000000000 995926 995929 120434 (by decide +kernel)
  have n171581 : Cert 171581 1004378 1004381 120528 := certify 171581 120528107330000000000000 120528107420000000000000 24892978840000000000000 24892978940000000000000 1004378 1004381 120528 (by decide +kernel)
  have n173210 : Cert 173210 1013024 1013027 120622 := certify 173210 120622600060000000000000 120622600150000000000000 24900815660000000000000 24900815760000000000000 1013024 1013027 120622 (by decide +kernel)
  have n174924 : Cert 174924 1022114 1022117 120721 := certify 174924 120721068680000000000000 120721068770000000000000 24908975690000000000000 24908975790000000000000 1022114 1022117 120721 (by decide +kernel)
  have n176617 : Cert 176617 1031086 1031089 120817 := certify 176617 120817388210000000000000 120817388300000000000000 24916951200000000000000 24916951300000000000000 1031086 1031089 120817 (by decide +kernel)
  have n178383 : Cert 178383 1040437 1040440 120916 := certify 178383 120916881990000000000000 120916882080000000000000 24925182860000000000000 24925182960000000000000 1040437 1040440 120916 (by decide +kernel)
  have n180030 : Cert 180030 1049151 1049154 121008 := certify 180030 121008787780000000000000 121008787870000000000000 24932780720000000000000 24932780810000000000000 1049151 1049154 121008 (by decide +kernel)
  have n181920 : Cert 181920 1059143 1059146 121113 := certify 181920 121113223040000000000000 121113223130000000000000 24941407380000000000000 24941407480000000000000 1059143 1059146 121113 (by decide +kernel)
  have n183632 : Cert 183632 1068186 1068189 121206 := certify 183632 121206890290000000000000 121206890380000000000000 24949138250000000000000 24949138350000000000000 1068186 1068189 121206 (by decide +kernel)
  have n185476 : Cert 185476 1077919 1077922 121306 := certify 185476 121306807680000000000000 121306807770000000000000 24957378400000000000000 24957378490000000000000 1077919 1077922 121306 (by decide +kernel)
  have c132528 : Closed constant 132528 133957 := cell 132528 133957 794851 794854 117945 802602 802605 118052 12370 12490 10929 36404 n132528 n133957 pi132528 pi133957 (by decide)
  have c133957 : Closed constant 133957 135387 := cell 133957 135387 802602 802605 118052 810351 810354 118158 12490 12609 10998 36600 n133957 n135387 pi133957 pi135387 (by decide)
  have c135387 : Closed constant 135387 136807 := cell 135387 136807 810351 810354 118158 818039 818042 118263 12609 12741 11066 36794 n135387 n136807 pi135387 pi136807 (by decide)
  have c136807 : Closed constant 136807 138381 := cell 136807 138381 818039 818042 118263 826552 826555 118377 12741 12873 11134 36987 n136807 n138381 pi136807 pi138381 (by decide)
  have c138381 : Closed constant 138381 139958 := cell 138381 139958 826552 826555 118377 835074 835077 118490 12873 13004 11208 37199 n138381 n139958 pi138381 pi139958 (by decide)
  have c139958 : Closed constant 139958 141525 := cell 139958 141525 835074 835077 118490 843534 843537 118602 13004 13140 11283 37410 n139958 n141525 pi139958 pi141525 (by decide)
  have c141525 : Closed constant 141525 143152 := cell 141525 143152 843534 843537 118602 852309 852312 118716 13140 13274 11357 37619 n141525 n143152 pi141525 pi143152 (by decide)
  have c143152 : Closed constant 143152 144758 := cell 143152 144758 852309 852312 118716 860963 860966 118828 13274 13403 11433 37835 n143152 n144758 pi143152 pi144758 (by decide)
  have c144758 : Closed constant 144758 146306 := cell 144758 146306 860963 860966 118828 869297 869300 118934 13403 13534 11508 38047 n144758 n146306 pi144758 pi146306 (by decide)
  have c146306 : Closed constant 146306 147878 := cell 146306 147878 869297 869300 118934 877752 877755 119041 13534 13668 11579 38249 n146306 n147878 pi146306 pi147878 (by decide)
  have c147878 : Closed constant 147878 149487 := cell 147878 149487 877752 877755 119041 886399 886402 119149 13668 13803 11652 38454 n147878 n149487 pi147878 pi149487 (by decide)
  have c149487 : Closed constant 149487 151110 := cell 149487 151110 886399 886402 119149 895113 895116 119257 13803 13941 11726 38663 n149487 n151110 pi149487 pi151110 (by decide)
  have c151110 : Closed constant 151110 152770 := cell 151110 152770 895113 895116 119257 904017 904020 119366 13941 14087 11800 38872 n151110 n152770 pi151110 pi152770 (by decide)
  have c152770 : Closed constant 152770 154528 := cell 152770 154528 904017 904020 119366 913438 913441 119481 14087 14233 11875 39085 n152770 n154528 pi152770 pi154528 (by decide)
  have c154528 : Closed constant 154528 156288 := cell 154528 156288 913438 913441 119481 922861 922864 119594 14233 14380 11955 39310 n154528 n156288 pi154528 pi156288 (by decide)
  have c156288 : Closed constant 156288 158062 := cell 156288 158062 922861 922864 119594 932350 932353 119707 14380 14526 12034 39533 n156288 n158062 pi156288 pi158062 (by decide)
  have c158062 : Closed constant 158062 159825 := cell 158062 159825 932350 932353 119707 941771 941774 119818 14526 14671 12114 39757 n158062 n159825 pi158062 pi159825 (by decide)
  have c159825 : Closed constant 159825 161578 := cell 159825 161578 941771 941774 119818 951130 951133 119927 14671 14816 12192 39978 n159825 n161578 pi159825 pi161578 (by decide)
  have c161578 : Closed constant 161578 163332 := cell 161578 163332 951130 951133 119927 960487 960490 120035 14816 14959 12270 40196 n161578 n163332 pi161578 pi163332 (by decide)
  have c163332 : Closed constant 163332 165064 := cell 163332 165064 960487 960490 120035 969717 969720 120140 14959 15099 12348 40414 n163332 n165064 pi163332 pi165064 (by decide)
  have c165064 : Closed constant 165064 166761 := cell 165064 166761 969717 969720 120140 978753 978756 120243 15099 15233 12424 40628 n165064 n166761 pi165064 pi166761 (by decide)
  have c166761 : Closed constant 166761 168387 := cell 166761 168387 978753 978756 120243 987404 987407 120340 15233 15365 12498 40836 n166761 n168387 pi166761 pi168387 (by decide)
  have c168387 : Closed constant 168387 169990 := cell 168387 169990 987404 987407 120340 995926 995929 120434 15365 15496 12569 41034 n168387 n169990 pi168387 pi169990 (by decide)
  have c169990 : Closed constant 169990 171581 := cell 169990 171581 995926 995929 120434 1004378 1004381 120528 15496 15630 12639 41229 n169990 n171581 pi169990 pi171581 (by decide)
  have c171581 : Closed constant 171581 173210 := cell 171581 173210 1004378 1004381 120528 1013024 1013027 120622 15630 15771 12708 41422 n171581 n173210 pi171581 pi173210 (by decide)
  have c173210 : Closed constant 173210 174924 := cell 173210 174924 1013024 1013027 120622 1022114 1022117 120721 15771 15910 12778 41618 n173210 n174924 pi173210 pi174924 (by decide)
  have c174924 : Closed constant 174924 176617 := cell 174924 176617 1022114 1022117 120721 1031086 1031089 120817 15910 16055 12851 41823 n174924 n176617 pi174924 pi176617 (by decide)
  have c176617 : Closed constant 176617 178383 := cell 176617 178383 1031086 1031089 120817 1040437 1040440 120916 16055 16190 12924 42025 n176617 n178383 pi176617 pi178383 (by decide)
  have c178383 : Closed constant 178383 180030 := cell 178383 180030 1040437 1040440 120916 1049151 1049154 121008 16190 16345 12999 42235 n178383 n180030 pi178383 pi180030 (by decide)
  have c180030 : Closed constant 180030 181920 := cell 180030 181920 1049151 1049154 121008 1059143 1059146 121113 16345 16485 13068 42429 n180030 n181920 pi180030 pi181920 (by decide)
  have c181920 : Closed constant 181920 183632 := cell 181920 183632 1059143 1059146 121113 1068186 1068189 121206 16485 16636 13149 42652 n181920 n183632 pi181920 pi183632 (by decide)
  have c183632 : Closed constant 183632 185476 := cell 183632 185476 1068186 1068189 121206 1077919 1077922 121306 16636 16783 13220 42852 n183632 n185476 pi183632 pi185476 (by decide)
  exact ⟨pi185476,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c132528 c133957) (SchoenfeldBridge.join c135387 c136807)) (SchoenfeldBridge.join (SchoenfeldBridge.join c138381 c139958) (SchoenfeldBridge.join c141525 c143152))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c144758 c146306) (SchoenfeldBridge.join c147878 c149487)) (SchoenfeldBridge.join (SchoenfeldBridge.join c151110 c152770) (SchoenfeldBridge.join c154528 c156288)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c158062 c159825) (SchoenfeldBridge.join c161578 c163332)) (SchoenfeldBridge.join (SchoenfeldBridge.join c165064 c166761) (SchoenfeldBridge.join c168387 c169990))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c171581 c173210) (SchoenfeldBridge.join c174924 c176617)) (SchoenfeldBridge.join (SchoenfeldBridge.join c178383 c180030) (SchoenfeldBridge.join c181920 c183632)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step185476 : Step 185476 253279 16783 22296 := by
  intro pi185476
  have pi186500 : primeCount 186500 = 16879 := by
    have hd : countDiff 185476 1024 = 96 := by decide +kernel
    exact (count_add 185476 1024 (by decide)).trans (by rw [pi185476,hd])
  have pi187274 : primeCount 187274 = 16944 := by
    have hd : countDiff 186500 774 = 65 := by decide +kernel
    exact (count_add 186500 774 (by decide)).trans (by rw [pi186500,hd])
  have pi188298 : primeCount 188298 = 17020 := by
    have hd : countDiff 187274 1024 = 76 := by decide +kernel
    exact (count_add 187274 1024 (by decide)).trans (by rw [pi187274,hd])
  have pi189244 : primeCount 189244 = 17099 := by
    have hd : countDiff 188298 946 = 79 := by decide +kernel
    exact (count_add 188298 946 (by decide)).trans (by rw [pi188298,hd])
  have pi190268 : primeCount 190268 = 17185 := by
    have hd : countDiff 189244 1024 = 86 := by decide +kernel
    exact (count_add 189244 1024 (by decide)).trans (by rw [pi189244,hd])
  have pi191144 : primeCount 191144 = 17259 := by
    have hd : countDiff 190268 876 = 74 := by decide +kernel
    exact (count_add 190268 876 (by decide)).trans (by rw [pi190268,hd])
  have pi192168 : primeCount 192168 = 17341 := by
    have hd : countDiff 191144 1024 = 82 := by decide +kernel
    exact (count_add 191144 1024 (by decide)).trans (by rw [pi191144,hd])
  have pi193105 : primeCount 193105 = 17424 := by
    have hd : countDiff 192168 937 = 83 := by decide +kernel
    exact (count_add 192168 937 (by decide)).trans (by rw [pi192168,hd])
  have pi194129 : primeCount 194129 = 17511 := by
    have hd : countDiff 193105 1024 = 87 := by decide +kernel
    exact (count_add 193105 1024 (by decide)).trans (by rw [pi193105,hd])
  have pi195130 : primeCount 195130 = 17585 := by
    have hd : countDiff 194129 1001 = 74 := by decide +kernel
    exact (count_add 194129 1001 (by decide)).trans (by rw [pi194129,hd])
  have pi196154 : primeCount 196154 = 17669 := by
    have hd : countDiff 195130 1024 = 84 := by decide +kernel
    exact (count_add 195130 1024 (by decide)).trans (by rw [pi195130,hd])
  have pi197108 : primeCount 197108 = 17744 := by
    have hd : countDiff 196154 954 = 75 := by decide +kernel
    exact (count_add 196154 954 (by decide)).trans (by rw [pi196154,hd])
  have pi198132 : primeCount 198132 = 17832 := by
    have hd : countDiff 197108 1024 = 88 := by decide +kernel
    exact (count_add 197108 1024 (by decide)).trans (by rw [pi197108,hd])
  have pi199062 : primeCount 199062 = 17912 := by
    have hd : countDiff 198132 930 = 80 := by decide +kernel
    exact (count_add 198132 930 (by decide)).trans (by rw [pi198132,hd])
  have pi200086 : primeCount 200086 = 17992 := by
    have hd : countDiff 199062 1024 = 80 := by decide +kernel
    exact (count_add 199062 1024 (by decide)).trans (by rw [pi199062,hd])
  have pi201110 : primeCount 201110 = 18069 := by
    have hd : countDiff 200086 1024 = 77 := by decide +kernel
    exact (count_add 200086 1024 (by decide)).trans (by rw [pi200086,hd])
  have pi201128 : primeCount 201128 = 18071 := by
    have hd : countDiff 201110 18 = 2 := by decide +kernel
    exact (count_add 201110 18 (by decide)).trans (by rw [pi201110,hd])
  have pi202152 : primeCount 202152 = 18161 := by
    have hd : countDiff 201128 1024 = 90 := by decide +kernel
    exact (count_add 201128 1024 (by decide)).trans (by rw [pi201128,hd])
  have pi203086 : primeCount 203086 = 18232 := by
    have hd : countDiff 202152 934 = 71 := by decide +kernel
    exact (count_add 202152 934 (by decide)).trans (by rw [pi202152,hd])
  have pi204110 : primeCount 204110 = 18313 := by
    have hd : countDiff 203086 1024 = 81 := by decide +kernel
    exact (count_add 203086 1024 (by decide)).trans (by rw [pi203086,hd])
  have pi205070 : primeCount 205070 = 18387 := by
    have hd : countDiff 204110 960 = 74 := by decide +kernel
    exact (count_add 204110 960 (by decide)).trans (by rw [pi204110,hd])
  have pi206094 : primeCount 206094 = 18475 := by
    have hd : countDiff 205070 1024 = 88 := by decide +kernel
    exact (count_add 205070 1024 (by decide)).trans (by rw [pi205070,hd])
  have pi206982 : primeCount 206982 = 18546 := by
    have hd : countDiff 206094 888 = 71 := by decide +kernel
    exact (count_add 206094 888 (by decide)).trans (by rw [pi206094,hd])
  have pi208006 : primeCount 208006 = 18636 := by
    have hd : countDiff 206982 1024 = 90 := by decide +kernel
    exact (count_add 206982 1024 (by decide)).trans (by rw [pi206982,hd])
  have pi208943 : primeCount 208943 = 18714 := by
    have hd : countDiff 208006 937 = 78 := by decide +kernel
    exact (count_add 208006 937 (by decide)).trans (by rw [pi208006,hd])
  have pi209967 : primeCount 209967 = 18803 := by
    have hd : countDiff 208943 1024 = 89 := by decide +kernel
    exact (count_add 208943 1024 (by decide)).trans (by rw [pi208943,hd])
  have pi210991 : primeCount 210991 = 18891 := by
    have hd : countDiff 209967 1024 = 88 := by decide +kernel
    exact (count_add 209967 1024 (by decide)).trans (by rw [pi209967,hd])
  have pi211017 : primeCount 211017 = 18892 := by
    have hd : countDiff 210991 26 = 1 := by decide +kernel
    exact (count_add 210991 26 (by decide)).trans (by rw [pi210991,hd])
  have pi212041 : primeCount 212041 = 18979 := by
    have hd : countDiff 211017 1024 = 87 := by decide +kernel
    exact (count_add 211017 1024 (by decide)).trans (by rw [pi211017,hd])
  have pi213065 : primeCount 213065 = 19050 := by
    have hd : countDiff 212041 1024 = 71 := by decide +kernel
    exact (count_add 212041 1024 (by decide)).trans (by rw [pi212041,hd])
  have pi213216 : primeCount 213216 = 19064 := by
    have hd : countDiff 213065 151 = 14 := by decide +kernel
    exact (count_add 213065 151 (by decide)).trans (by rw [pi213065,hd])
  have pi214240 : primeCount 214240 = 19150 := by
    have hd : countDiff 213216 1024 = 86 := by decide +kernel
    exact (count_add 213216 1024 (by decide)).trans (by rw [pi213216,hd])
  have pi215264 : primeCount 215264 = 19229 := by
    have hd : countDiff 214240 1024 = 79 := by decide +kernel
    exact (count_add 214240 1024 (by decide)).trans (by rw [pi214240,hd])
  have pi215344 : primeCount 215344 = 19235 := by
    have hd : countDiff 215264 80 = 6 := by decide +kernel
    exact (count_add 215264 80 (by decide)).trans (by rw [pi215264,hd])
  have pi216368 : primeCount 216368 = 19312 := by
    have hd : countDiff 215344 1024 = 77 := by decide +kernel
    exact (count_add 215344 1024 (by decide)).trans (by rw [pi215344,hd])
  have pi217392 : primeCount 217392 = 19398 := by
    have hd : countDiff 216368 1024 = 86 := by decide +kernel
    exact (count_add 216368 1024 (by decide)).trans (by rw [pi216368,hd])
  have pi217461 : primeCount 217461 = 19405 := by
    have hd : countDiff 217392 69 = 7 := by decide +kernel
    exact (count_add 217392 69 (by decide)).trans (by rw [pi217392,hd])
  have pi218485 : primeCount 218485 = 19481 := by
    have hd : countDiff 217461 1024 = 76 := by decide +kernel
    exact (count_add 217461 1024 (by decide)).trans (by rw [pi217461,hd])
  have pi219509 : primeCount 219509 = 19567 := by
    have hd : countDiff 218485 1024 = 86 := by decide +kernel
    exact (count_add 218485 1024 (by decide)).trans (by rw [pi218485,hd])
  have pi219566 : primeCount 219566 = 19572 := by
    have hd : countDiff 219509 57 = 5 := by decide +kernel
    exact (count_add 219509 57 (by decide)).trans (by rw [pi219509,hd])
  have pi220590 : primeCount 220590 = 19663 := by
    have hd : countDiff 219566 1024 = 91 := by decide +kernel
    exact (count_add 219566 1024 (by decide)).trans (by rw [pi219566,hd])
  have pi221614 : primeCount 221614 = 19744 := by
    have hd : countDiff 220590 1024 = 81 := by decide +kernel
    exact (count_add 220590 1024 (by decide)).trans (by rw [pi220590,hd])
  have pi221637 : primeCount 221637 = 19746 := by
    have hd : countDiff 221614 23 = 2 := by decide +kernel
    exact (count_add 221614 23 (by decide)).trans (by rw [pi221614,hd])
  have pi222661 : primeCount 222661 = 19830 := by
    have hd : countDiff 221637 1024 = 84 := by decide +kernel
    exact (count_add 221637 1024 (by decide)).trans (by rw [pi221637,hd])
  have pi223685 : primeCount 223685 = 19916 := by
    have hd : countDiff 222661 1024 = 86 := by decide +kernel
    exact (count_add 222661 1024 (by decide)).trans (by rw [pi222661,hd])
  have pi223795 : primeCount 223795 = 19923 := by
    have hd : countDiff 223685 110 = 7 := by decide +kernel
    exact (count_add 223685 110 (by decide)).trans (by rw [pi223685,hd])
  have pi224819 : primeCount 224819 = 20005 := by
    have hd : countDiff 223795 1024 = 82 := by decide +kernel
    exact (count_add 223795 1024 (by decide)).trans (by rw [pi223795,hd])
  have pi225843 : primeCount 225843 = 20092 := by
    have hd : countDiff 224819 1024 = 87 := by decide +kernel
    exact (count_add 224819 1024 (by decide)).trans (by rw [pi224819,hd])
  have pi225992 : primeCount 225992 = 20104 := by
    have hd : countDiff 225843 149 = 12 := by decide +kernel
    exact (count_add 225843 149 (by decide)).trans (by rw [pi225843,hd])
  have pi227016 : primeCount 227016 = 20181 := by
    have hd : countDiff 225992 1024 = 77 := by decide +kernel
    exact (count_add 225992 1024 (by decide)).trans (by rw [pi225992,hd])
  have pi228040 : primeCount 228040 = 20262 := by
    have hd : countDiff 227016 1024 = 81 := by decide +kernel
    exact (count_add 227016 1024 (by decide)).trans (by rw [pi227016,hd])
  have pi228241 : primeCount 228241 = 20278 := by
    have hd : countDiff 228040 201 = 16 := by decide +kernel
    exact (count_add 228040 201 (by decide)).trans (by rw [pi228040,hd])
  have pi229265 : primeCount 229265 = 20372 := by
    have hd : countDiff 228241 1024 = 94 := by decide +kernel
    exact (count_add 228241 1024 (by decide)).trans (by rw [pi228241,hd])
  have pi230289 : primeCount 230289 = 20462 := by
    have hd : countDiff 229265 1024 = 90 := by decide +kernel
    exact (count_add 229265 1024 (by decide)).trans (by rw [pi229265,hd])
  have pi230405 : primeCount 230405 = 20476 := by
    have hd : countDiff 230289 116 = 14 := by decide +kernel
    exact (count_add 230289 116 (by decide)).trans (by rw [pi230289,hd])
  have pi231429 : primeCount 231429 = 20552 := by
    have hd : countDiff 230405 1024 = 76 := by decide +kernel
    exact (count_add 230405 1024 (by decide)).trans (by rw [pi230405,hd])
  have pi232453 : primeCount 232453 = 20633 := by
    have hd : countDiff 231429 1024 = 81 := by decide +kernel
    exact (count_add 231429 1024 (by decide)).trans (by rw [pi231429,hd])
  have pi232867 : primeCount 232867 = 20665 := by
    have hd : countDiff 232453 414 = 32 := by decide +kernel
    exact (count_add 232453 414 (by decide)).trans (by rw [pi232453,hd])
  have pi233891 : primeCount 233891 = 20737 := by
    have hd : countDiff 232867 1024 = 72 := by decide +kernel
    exact (count_add 232867 1024 (by decide)).trans (by rw [pi232867,hd])
  have pi234915 : primeCount 234915 = 20824 := by
    have hd : countDiff 233891 1024 = 87 := by decide +kernel
    exact (count_add 233891 1024 (by decide)).trans (by rw [pi233891,hd])
  have pi235222 : primeCount 235222 = 20851 := by
    have hd : countDiff 234915 307 = 27 := by decide +kernel
    exact (count_add 234915 307 (by decide)).trans (by rw [pi234915,hd])
  have pi236246 : primeCount 236246 = 20923 := by
    have hd : countDiff 235222 1024 = 72 := by decide +kernel
    exact (count_add 235222 1024 (by decide)).trans (by rw [pi235222,hd])
  have pi237270 : primeCount 237270 = 21003 := by
    have hd : countDiff 236246 1024 = 80 := by decide +kernel
    exact (count_add 236246 1024 (by decide)).trans (by rw [pi236246,hd])
  have pi237540 : primeCount 237540 = 21020 := by
    have hd : countDiff 237270 270 = 17 := by decide +kernel
    exact (count_add 237270 270 (by decide)).trans (by rw [pi237270,hd])
  have pi238564 : primeCount 238564 = 21107 := by
    have hd : countDiff 237540 1024 = 87 := by decide +kernel
    exact (count_add 237540 1024 (by decide)).trans (by rw [pi237540,hd])
  have pi239588 : primeCount 239588 = 21189 := by
    have hd : countDiff 238564 1024 = 82 := by decide +kernel
    exact (count_add 238564 1024 (by decide)).trans (by rw [pi238564,hd])
  have pi239650 : primeCount 239650 = 21194 := by
    have hd : countDiff 239588 62 = 5 := by decide +kernel
    exact (count_add 239588 62 (by decide)).trans (by rw [pi239588,hd])
  have pi240674 : primeCount 240674 = 21274 := by
    have hd : countDiff 239650 1024 = 80 := by decide +kernel
    exact (count_add 239650 1024 (by decide)).trans (by rw [pi239650,hd])
  have pi241698 : primeCount 241698 = 21363 := by
    have hd : countDiff 240674 1024 = 89 := by decide +kernel
    exact (count_add 240674 1024 (by decide)).trans (by rw [pi240674,hd])
  have pi241821 : primeCount 241821 = 21373 := by
    have hd : countDiff 241698 123 = 10 := by decide +kernel
    exact (count_add 241698 123 (by decide)).trans (by rw [pi241698,hd])
  have pi242845 : primeCount 242845 = 21458 := by
    have hd : countDiff 241821 1024 = 85 := by decide +kernel
    exact (count_add 241821 1024 (by decide)).trans (by rw [pi241821,hd])
  have pi243869 : primeCount 243869 = 21537 := by
    have hd : countDiff 242845 1024 = 79 := by decide +kernel
    exact (count_add 242845 1024 (by decide)).trans (by rw [pi242845,hd])
  have pi244057 : primeCount 244057 = 21550 := by
    have hd : countDiff 243869 188 = 13 := by decide +kernel
    exact (count_add 243869 188 (by decide)).trans (by rw [pi243869,hd])
  have pi245081 : primeCount 245081 = 21638 := by
    have hd : countDiff 244057 1024 = 88 := by decide +kernel
    exact (count_add 244057 1024 (by decide)).trans (by rw [pi244057,hd])
  have pi246105 : primeCount 246105 = 21718 := by
    have hd : countDiff 245081 1024 = 80 := by decide +kernel
    exact (count_add 245081 1024 (by decide)).trans (by rw [pi245081,hd])
  have pi246269 : primeCount 246269 = 21734 := by
    have hd : countDiff 246105 164 = 16 := by decide +kernel
    exact (count_add 246105 164 (by decide)).trans (by rw [pi246105,hd])
  have pi247293 : primeCount 247293 = 21815 := by
    have hd : countDiff 246269 1024 = 81 := by decide +kernel
    exact (count_add 246269 1024 (by decide)).trans (by rw [pi246269,hd])
  have pi248317 : primeCount 248317 = 21906 := by
    have hd : countDiff 247293 1024 = 91 := by decide +kernel
    exact (count_add 247293 1024 (by decide)).trans (by rw [pi247293,hd])
  have pi248570 : primeCount 248570 = 21925 := by
    have hd : countDiff 248317 253 = 19 := by decide +kernel
    exact (count_add 248317 253 (by decide)).trans (by rw [pi248317,hd])
  have pi249594 : primeCount 249594 = 22014 := by
    have hd : countDiff 248570 1024 = 89 := by decide +kernel
    exact (count_add 248570 1024 (by decide)).trans (by rw [pi248570,hd])
  have pi250618 : primeCount 250618 = 22080 := by
    have hd : countDiff 249594 1024 = 66 := by decide +kernel
    exact (count_add 249594 1024 (by decide)).trans (by rw [pi249594,hd])
  have pi250961 : primeCount 250961 = 22110 := by
    have hd : countDiff 250618 343 = 30 := by decide +kernel
    exact (count_add 250618 343 (by decide)).trans (by rw [pi250618,hd])
  have pi251985 : primeCount 251985 = 22203 := by
    have hd : countDiff 250961 1024 = 93 := by decide +kernel
    exact (count_add 250961 1024 (by decide)).trans (by rw [pi250961,hd])
  have pi253009 : primeCount 253009 = 22282 := by
    have hd : countDiff 251985 1024 = 79 := by decide +kernel
    exact (count_add 251985 1024 (by decide)).trans (by rw [pi251985,hd])
  have pi253279 : primeCount 253279 = 22296 := by
    have hd : countDiff 253009 270 = 14 := by decide +kernel
    exact (count_add 253009 270 (by decide)).trans (by rw [pi253009,hd])
  have n185476 : Cert 185476 1077919 1077922 121306 := certify 185476 121306807680000000000000 121306807770000000000000 24957378400000000000000 24957378490000000000000 1077919 1077922 121306 (by decide +kernel)
  have n187274 : Cert 187274 1087401 1087404 121403 := certify 187274 121403280600000000000000 121403280690000000000000 24965328040000000000000 24965328140000000000000 1087401 1087404 121403 (by decide +kernel)
  have n189244 : Cert 189244 1097782 1097785 121507 := certify 189244 121507924620000000000000 121507924710000000000000 24973943860000000000000 24973943960000000000000 1097782 1097785 121507 (by decide +kernel)
  have n191144 : Cert 191144 1107786 1107789 121607 := certify 191144 121607823450000000000000 121607823540000000000000 24982162080000000000000 24982162170000000000000 1107786 1107789 121607 (by decide +kernel)
  have n193105 : Cert 193105 1118102 1118105 121709 := certify 193105 121709893570000000000000 121709893660000000000000 24990551940000000000000 24990552040000000000000 1118102 1118105 121709 (by decide +kernel)
  have n195130 : Cert 195130 1128745 1128748 121814 := certify 195130 121814212780000000000000 121814212870000000000000 24999119400000000000000 24999119500000000000000 1128745 1128748 121814 (by decide +kernel)
  have n197108 : Cert 197108 1139133 1139136 121915 := certify 197108 121915070760000000000000 121915070850000000000000 25007395640000000000000 25007395730000000000000 1139133 1139136 121915 (by decide +kernel)
  have n199062 : Cert 199062 1149387 1149390 122013 := certify 199062 122013716080000000000000 122013716170000000000000 25015483680000000000000 25015483780000000000000 1149387 1149390 122013 (by decide +kernel)
  have n201128 : Cert 201128 1160219 1160222 122116 := certify 201128 122116967960000000000000 122116968050000000000000 25023942420000000000000 25023942510000000000000 1160219 1160222 122116 (by decide +kernel)
  have n203086 : Cert 203086 1170476 1170479 122213 := certify 203086 122213848090000000000000 122213848180000000000000 25031872660000000000000 25031872760000000000000 1170476 1170479 122213 (by decide +kernel)
  have n205070 : Cert 205070 1180862 1180865 122311 := certify 205070 122311066590000000000000 122311066680000000000000 25039824280000000000000 25039824380000000000000 1180862 1180865 122311 (by decide +kernel)
  have n206982 : Cert 206982 1190863 1190866 122403 := certify 206982 122403871070000000000000 122403871160000000000000 25047408980000000000000 25047409080000000000000 1190863 1190866 122403 (by decide +kernel)
  have n208943 : Cert 208943 1201112 1201115 122498 := certify 208943 122498167620000000000000 122498167710000000000000 25055109740000000000000 25055109840000000000000 1201112 1201115 122498 (by decide +kernel)
  have n211017 : Cert 211017 1211944 1211947 122596 := certify 211017 122596939730000000000000 122596939820000000000000 25063169640000000000000 25063169740000000000000 1211944 1211947 122596 (by decide +kernel)
  have n213216 : Cert 213216 1223418 1223421 122700 := certify 213216 122700610110000000000000 122700610200000000000000 25071622270000000000000 25071622360000000000000 1223418 1223421 122700 (by decide +kernel)
  have n215344 : Cert 215344 1234513 1234516 122799 := certify 215344 122799920240000000000000 122799920330000000000000 25079712690000000000000 25079712780000000000000 1234513 1234516 122799 (by decide +kernel)
  have n217461 : Cert 217461 1245542 1245545 122897 := certify 217461 122897747990000000000000 122897748080000000000000 25087675950000000000000 25087676050000000000000 1245542 1245545 122897 (by decide +kernel)
  have n219566 : Cert 219566 1256500 1256503 122994 := certify 219566 122994081450000000000000 122994081540000000000000 25095511380000000000000 25095511480000000000000 1256500 1256503 122994 (by decide +kernel)
  have n221637 : Cert 221637 1267272 1267275 123087 := certify 221637 123087961830000000000000 123087961920000000000000 25103141390000000000000 25103141490000000000000 1267272 1267275 123087 (by decide +kernel)
  have n223795 : Cert 223795 1278488 1278491 123184 := certify 223795 123184857290000000000000 123184857380000000000000 25111010340000000000000 25111010440000000000000 1278488 1278491 123184 (by decide +kernel)
  have n225992 : Cert 225992 1289898 1289901 123282 := certify 225992 123282548750000000000000 123282548840000000000000 25118937680000000000000 25118937780000000000000 1289898 1289901 123282 (by decide +kernel)
  have n228241 : Cert 228241 1301569 1301572 123381 := certify 228241 123381573630000000000000 123381573720000000000000 25126966810000000000000 25126966900000000000000 1301569 1301572 123381 (by decide +kernel)
  have n230405 : Cert 230405 1312789 1312792 123475 := certify 230405 123475939040000000000000 123475939130000000000000 25134612140000000000000 25134612240000000000000 1312789 1312792 123475 (by decide +kernel)
  have n232867 : Cert 232867 1325545 1325548 123582 := certify 232867 123582227500000000000000 123582227590000000000000 25143216470000000000000 25143216560000000000000 1325545 1325548 123582 (by decide +kernel)
  have n235222 : Cert 235222 1337736 1337739 123682 := certify 235222 123682850240000000000000 123682850330000000000000 25151355320000000000000 25151355420000000000000 1337736 1337739 123682 (by decide +kernel)
  have n237540 : Cert 237540 1349726 1349729 123780 := certify 237540 123780913050000000000000 123780913140000000000000 25159280750000000000000 25159280850000000000000 1349726 1349729 123780 (by decide +kernel)
  have n239650 : Cert 239650 1360631 1360634 123869 := certify 239650 123869348000000000000000 123869348090000000000000 25166422670000000000000 25166422770000000000000 1360631 1360634 123869 (by decide +kernel)
  have n241821 : Cert 241821 1371844 1371847 123959 := certify 241821 123959530580000000000000 123959530670000000000000 25173700490000000000000 25173700580000000000000 1371844 1371847 123959 (by decide +kernel)
  have n244057 : Cert 244057 1383384 1383387 124051 := certify 244057 124051570790000000000000 124051570880000000000000 25181122750000000000000 25181122850000000000000 1383384 1383387 124051 (by decide +kernel)
  have n246269 : Cert 246269 1394792 1394795 124141 := certify 246269 124141797090000000000000 124141797180000000000000 25188393400000000000000 25188393490000000000000 1394792 1394795 124141 (by decide +kernel)
  have n248570 : Cert 248570 1406650 1406653 124234 := certify 248570 124234797700000000000000 124234797790000000000000 25195882070000000000000 25195882170000000000000 1406650 1406653 124234 (by decide +kernel)
  have n250961 : Cert 250961 1418963 1418966 124330 := certify 250961 124330528230000000000000 124330528320000000000000 25203584720000000000000 25203584820000000000000 1418963 1418966 124330 (by decide +kernel)
  have n253279 : Cert 253279 1430891 1430894 124422 := certify 253279 124422469220000000000000 124422469310000000000000 25210976870000000000000 25210976970000000000000 1430891 1430894 124422 (by decide +kernel)
  have c185476 : Closed constant 185476 187274 := cell 185476 187274 1077919 1077922 121306 1087401 1087404 121403 16783 16944 13297 43066 n185476 n187274 pi185476 pi187274 (by decide)
  have c187274 : Closed constant 187274 189244 := cell 187274 189244 1087401 1087404 121403 1097782 1097785 121507 16944 17099 13373 43275 n187274 n189244 pi187274 pi189244 (by decide)
  have c189244 : Closed constant 189244 191144 := cell 189244 191144 1097782 1097785 121507 1107786 1107789 121607 17099 17259 13454 43502 n189244 n191144 pi189244 pi191144 (by decide)
  have c191144 : Closed constant 191144 193105 := cell 191144 193105 1107786 1107789 121607 1118102 1118105 121709 17259 17424 13533 43720 n191144 n193105 pi191144 pi193105 (by decide)
  have c193105 : Closed constant 193105 195130 := cell 193105 195130 1118102 1118105 121709 1128745 1128748 121814 17424 17585 13613 43943 n193105 n195130 pi193105 pi195130 (by decide)
  have c195130 : Closed constant 195130 197108 := cell 195130 197108 1128745 1128748 121814 1139133 1139136 121915 17585 17744 13696 44173 n195130 n197108 pi195130 pi197108 (by decide)
  have c197108 : Closed constant 197108 199062 := cell 197108 199062 1139133 1139136 121915 1149387 1149390 122013 17744 17912 13777 44396 n197108 n199062 pi197108 pi199062 (by decide)
  have c199062 : Closed constant 199062 201128 := cell 199062 201128 1149387 1149390 122013 1160219 1160222 122116 17912 18071 13856 44616 n199062 n201128 pi199062 pi201128 (by decide)
  have c201128 : Closed constant 201128 203086 := cell 201128 203086 1160219 1160222 122116 1170476 1170479 122213 18071 18232 13940 44847 n201128 n203086 pi201128 pi203086 (by decide)
  have c203086 : Closed constant 203086 205070 := cell 203086 205070 1170476 1170479 122213 1180862 1180865 122311 18232 18387 14019 45065 n203086 n205070 pi203086 pi205070 (by decide)
  have c205070 : Closed constant 205070 206982 := cell 205070 206982 1180862 1180865 122311 1190863 1190866 122403 18387 18546 14098 45284 n205070 n206982 pi205070 pi206982 (by decide)
  have c206982 : Closed constant 206982 208943 := cell 206982 208943 1190863 1190866 122403 1201112 1201115 122498 18546 18714 14174 45495 n206982 n208943 pi206982 pi208943 (by decide)
  have c208943 : Closed constant 208943 211017 := cell 208943 211017 1201112 1201115 122498 1211944 1211947 122596 18714 18892 14252 45710 n208943 n211017 pi208943 pi211017 (by decide)
  have c211017 : Closed constant 211017 213216 := cell 211017 213216 1211944 1211947 122596 1223418 1223421 122700 18892 19064 14334 45936 n211017 n213216 pi211017 pi213216 (by decide)
  have c213216 : Closed constant 213216 215344 := cell 213216 215344 1223418 1223421 122700 1234513 1234516 122799 19064 19235 14421 46175 n213216 n215344 pi213216 pi215344 (by decide)
  have c215344 : Closed constant 215344 217461 := cell 215344 217461 1234513 1234516 122799 1245542 1245545 122897 19235 19405 14505 46405 n215344 n217461 pi215344 pi217461 (by decide)
  have c217461 : Closed constant 217461 219566 := cell 217461 219566 1245542 1245545 122897 1256500 1256503 122994 19405 19572 14587 46632 n217461 n219566 pi217461 pi219566 (by decide)
  have c219566 : Closed constant 219566 221637 := cell 219566 221637 1256500 1256503 122994 1267272 1267275 123087 19572 19746 14669 46857 n219566 n221637 pi219566 pi221637 (by decide)
  have c221637 : Closed constant 221637 223795 := cell 221637 223795 1267272 1267275 123087 1278488 1278491 123184 19746 19923 14750 47078 n221637 n223795 pi221637 pi223795 (by decide)
  have c223795 : Closed constant 223795 225992 := cell 223795 225992 1278488 1278491 123184 1289898 1289901 123282 19923 20104 14833 47306 n223795 n225992 pi223795 pi225992 (by decide)
  have c225992 : Closed constant 225992 228241 := cell 225992 228241 1289898 1289901 123282 1301569 1301572 123381 20104 20278 14917 47538 n225992 n228241 pi225992 pi228241 (by decide)
  have c228241 : Closed constant 228241 230405 := cell 228241 230405 1301569 1301572 123381 1312789 1312792 123475 20278 20476 15003 47774 n228241 n230405 pi228241 pi230405 (by decide)
  have c230405 : Closed constant 230405 232867 := cell 230405 232867 1312789 1312792 123475 1325545 1325548 123582 20476 20665 15086 48000 n230405 n232867 pi230405 pi232867 (by decide)
  have c232867 : Closed constant 232867 235222 := cell 232867 235222 1325545 1325548 123582 1337736 1337739 123682 20665 20851 15180 48256 n232867 n235222 pi232867 pi235222 (by decide)
  have c235222 : Closed constant 235222 237540 := cell 235222 237540 1337736 1337739 123682 1349726 1349729 123780 20851 21020 15268 48499 n235222 n237540 pi235222 pi237540 (by decide)
  have c237540 : Closed constant 237540 239650 := cell 237540 239650 1349726 1349729 123780 1360631 1360634 123869 21020 21194 15356 48738 n237540 n239650 pi237540 pi239650 (by decide)
  have c239650 : Closed constant 239650 241821 := cell 239650 241821 1360631 1360634 123869 1371844 1371847 123959 21194 21373 15435 48954 n239650 n241821 pi239650 pi241821 (by decide)
  have c241821 : Closed constant 241821 244057 := cell 241821 244057 1371844 1371847 123959 1383384 1383387 124051 21373 21550 15516 49175 n241821 n244057 pi241821 pi244057 (by decide)
  have c244057 : Closed constant 244057 246269 := cell 244057 246269 1383384 1383387 124051 1394792 1394795 124141 21550 21734 15599 49402 n244057 n246269 pi244057 pi246269 (by decide)
  have c246269 : Closed constant 246269 248570 := cell 246269 248570 1394792 1394795 124141 1406650 1406653 124234 21734 21925 15681 49625 n246269 n248570 pi246269 pi248570 (by decide)
  have c248570 : Closed constant 248570 250961 := cell 248570 250961 1406650 1406653 124234 1418963 1418966 124330 21925 22110 15766 49856 n248570 n250961 pi248570 pi250961 (by decide)
  have c250961 : Closed constant 250961 253279 := cell 250961 253279 1418963 1418966 124330 1430891 1430894 124422 22110 22296 15854 50096 n250961 n253279 pi250961 pi253279 (by decide)
  exact ⟨pi253279,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c185476 c187274) (SchoenfeldBridge.join c189244 c191144)) (SchoenfeldBridge.join (SchoenfeldBridge.join c193105 c195130) (SchoenfeldBridge.join c197108 c199062))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c201128 c203086) (SchoenfeldBridge.join c205070 c206982)) (SchoenfeldBridge.join (SchoenfeldBridge.join c208943 c211017) (SchoenfeldBridge.join c213216 c215344)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c217461 c219566) (SchoenfeldBridge.join c221637 c223795)) (SchoenfeldBridge.join (SchoenfeldBridge.join c225992 c228241) (SchoenfeldBridge.join c230405 c232867))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c235222 c237540) (SchoenfeldBridge.join c239650 c241821)) (SchoenfeldBridge.join (SchoenfeldBridge.join c244057 c246269) (SchoenfeldBridge.join c248570 c250961)))))⟩

private theorem covered : Closed constant 2657 253279 := by
  have first := chain (chain step2657 step3621) (chain step5690 step9205)
  have middle := chain (chain step15262 step25127) (chain step40005 step61910)
  have last := chain (chain step91820 step132528) step185476
  exact (chain (chain first middle) last initial).2

theorem restricted (x : ℝ) (hx : 2657 ≤ x) (hupper : x ≤ 250000) :
    |(primeCount ⌊x⌋₊ : ℝ) - liC constant x| ≤ budget x := by
  apply covered x
  · exact_mod_cast hx
  · exact hupper.trans (by norm_num)

end SchoenAssemble
end SchoenfeldPiQuarterMillion

theorem Conjectures.Cuts.Taskbd114848783d83cf40f4abf8 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   have x2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log (2 : ℝ)) + ∑' (x2 : ℕ), Real.log (2 : ℝ) ^ (x2 + (1 : ℕ)) / (↑(x2 + (1 : ℕ)) * ↑(x2 + (1 : ℕ)).factorial);   ∀ (x3 : ℝ), (2657 : ℝ) ≤ x3 → x3 ≤ (250000 : ℝ) → |↑(Finset.filter Nat.Prime (Finset.range (⌊x3⌋₊ + (1 : ℕ)))).card - ((∫ (x6 : ℝ) in (2 : ℝ)..x3, (1 : ℝ) / Real.log x6) + x2)| ≤ √x3 * Real.log x3 / ((8 : ℝ) * Real.pi)) := by
  intro _
  dsimp only
  intro x hx hupper
  exact SchoenfeldPiQuarterMillion.SchoenAssemble.restricted x hx hupper
