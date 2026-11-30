import Mathlib
import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import Conjectures.Goldbach.DeepPrimeMovingDiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
SPDX-License-Identifier: Apache-2.0
Balancing the explicit-formula smoothing remainder and its high-zero tail at
the same power 11/16 gives a short-interval prime estimate for both variables
in the asymmetric Goldbach problem. The zero-density, zero-free and truncation
inputs, and the packet split below, originate in DyadicCellShortPrimeFloor.
-/
namespace GoldbachBalancedShortPrimes
open Finset Filter GoldbachOC103 GoldbachDyadicBridge GoldbachPrimeBridge
open Vx V7e V86 V1e V6i
open scoped BigOperators Topology Classical
noncomputable section
private theorem smoothing_residual_le (X : ℝ) (hX : 1 ≤ X) :
    X^(11/16 : ℝ)*Real.log X +
      Real.sqrt X*Real.log X/X^(11/16 : ℝ) +
      X^2*Real.log X/(X^(11/16 : ℝ)*X) ≤
        3*X^(11/16 : ℝ)*Real.log X := by
  have hXp : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX
  have hid1 : Real.sqrt X / X^(11/16 : ℝ) = X^(-3/16 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hXp]
    norm_num
  have hid2 : X^2/(X^(11/16 : ℝ)*X)=X^(5/16 : ℝ) := by
    rw [← Real.rpow_add_one hXp.ne', ← Real.rpow_natCast X 2,
      ← Real.rpow_sub hXp]
    norm_num
  have h1 := Real.rpow_le_rpow_of_exponent_le hX
    (by norm_num : (-3/16 : ℝ) ≤ 11/16)
  have h2 := Real.rpow_le_rpow_of_exponent_le hX
    (by norm_num : (5/16 : ℝ) ≤ 11/16)
  have he1 : Real.sqrt X*Real.log X/X^(11/16 : ℝ)=X^(-3/16 : ℝ)*Real.log X := by
    rw [show Real.sqrt X*Real.log X/X^(11/16 : ℝ)=
      (Real.sqrt X/X^(11/16 : ℝ))*Real.log X by ring, hid1]
  have he2 : X^2*Real.log X/(X^(11/16 : ℝ)*X)=X^(5/16 : ℝ)*Real.log X := by
    rw [show X^2*Real.log X/(X^(11/16 : ℝ)*X)=
      (X^2/(X^(11/16 : ℝ)*X))*Real.log X by ring, hid2]
  rw [he1, he2]
  nlinarith [mul_le_mul_of_nonneg_right h1 hL, mul_le_mul_of_nonneg_right h2 hL]

private theorem high_packet_power_identity (X : ℝ) (hX : 0 < X) :
    X^2/(X^(11/16 : ℝ)*(X^(5/16 : ℝ))^2) = X^(11/16 : ℝ) := by
  rw [← Real.rpow_natCast (X^(5/16 : ℝ)) 2,
    ← Real.rpow_mul hX.le, ← Real.rpow_add hX,
    ← Real.rpow_natCast X 2, ← Real.rpow_sub hX]
  norm_num


/-- The two power-sized errors balance at x^(11/16). The low-zero term
is proportional to the interval length and saves four logarithms. -/
theorem window_error :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, (h:ℝ)≤X →
      ‖V42 h X‖ ≤ 2*(h:ℝ)*(C/(Real.log X)^4) +
        (576*C*(Real.log X)^14+3*D*Real.log X)*X^(11/16:ℝ) := by
  obtain ⟨C, hC, Xz, hz⟩ := actual_zero_weight_bounds
  obtain ⟨D, hD, hpoint⟩ := V10s
  obtain ⟨Xb, hb⟩ := eventual_pointwise_budgets D C C hD.le
  have hsm := eventually_power_log_bound (11/16) 1 2 1 0 (by norm_num) (by norm_num)
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [eventually_ge_atTop (max Xz Xb),hsm] with X hX hscale
  intro h hupper
  have hbud := hb X ((le_max_right _ _).trans hX)
  have hX4 := hbud.scale_ge_four
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hδ : 0 < X^(11/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hδ1 : 1 ≤ X^(11/16 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hsHalf : X^(11/16 : ℝ) ≤ X/2 := by
    have h' := hscale.2
    norm_num only [pow_zero,mul_one,Real.rpow_one,one_mul] at h'
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [mul_comm] using h')
  have hV : 0 < X^(5/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨hlo, hcount⟩ := hz X ((le_max_left _ _).trans hX) hX4
    hbud.log_ge_one hbud.split_ge_two hbud.split_le_scale
  let S := V3b X
  let A := S.filter (fun c => |c.val.1.im| ≤ X^(5/16 : ℝ))
  let R := S.filter (fun c => ¬ |c.val.1.im| ≤ X^(5/16 : ℝ))
  let K := C*(Real.log X)^14/(X^(5/16 : ℝ)*Real.sqrt (X^(5/16 : ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : ∀ c ∈ S, |c.val.1.im| ≤ X := by
    intro c hc
    exact (V5l X c).mp hc
  have hlow : (∑ c ∈ A, X^(c.val.1.re-1)) ≤ C/(Real.log X)^4 :=
    hlo A (fun c hc => (mem_filter.mp hc).2)
  have hhigh : ∀ v : ℝ, X^(5/16 : ℝ) ≤ v →
      (∑ c ∈ R.filter (fun c => |c.val.1.im| ≤ v), X^(c.val.1.re-1)) ≤
        K*v*Real.sqrt v := by
    intro v hv
    exact weight_count_clamp R X (X^(5/16 : ℝ)) K v hV hbud.split_le_scale hK hv
      (fun c hc => hS c (mem_filter.mp hc).1) hcount
  have hpacket := smoothed_packet_of_weight_bounds S (fun c => c.val.1)
    X X h (X^(11/16 : ℝ)) (X^(5/16 : ℝ)) (C/(Real.log X)^4) K
    (by linarith) le_rfl (by linarith) hh hupper hδ hsHalf hV hK
    (fun c _ => c.property.1.1) (fun c _ => c.property.1.2.1.le) hlow hhigh

  have hHigh : 576*X^2*K/(X^(11/16:ℝ)*Real.sqrt (X^(5/16:ℝ))) =
       576*C*(Real.log X)^14*X^(11/16:ℝ) := by
    dsimp only [K]
    rw [high_coefficient_normalization C X (X^(5/16:ℝ)) (X^(11/16:ℝ)) hV hδ]
    calc
      _ = 576*C*(Real.log X)^14*(X^2/(X^(11/16:ℝ)*(X^(5/16:ℝ))^2)) := by ring
      _ = _ := by rw [high_packet_power_identity X hXpos]
  have hres := hpoint X X (X^(11/16:ℝ)) X h hX4
    ⟨le_rfl,by linarith⟩ hupper hδ1 hsHalf (by linarith)
  have hr := hres.trans (mul_le_mul_of_nonneg_left (smoothing_residual_le X hX1) hD.le)
  let packet := V3q (fun u => ∑ c ∈ S, Ve u (h:ℝ) c.val.1) (X^(11/16:ℝ)) X
  have ht : ‖V42 h X‖ ≤ ‖V42 h X + packet‖ + ‖packet‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (V42 h X+packet) packet
  change ‖V42 h X+packet‖ ≤ _ at hr
  change ‖packet‖ ≤ _ at hpacket
  rw [hHigh] at hpacket
  linarith

/-- Uniform translated prime mass in every interval longer than x^(11/16+ε).
Only actual primes carry weight. -/
theorem prime_floor (a : ℝ) (ha : (11/16:ℝ)<a) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, (x:ℝ)^a ≤ (H:ℝ) → H ≤ x →
      (H:ℝ)/2 ≤ ∑ p ∈ Ioc x (x+H), primeLog p := by
  obtain ⟨C,D,hC,hD,hw⟩ := window_error
  obtain ⟨G,hG⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h1 := eventually_power_log_bound (11/16) a (576*C) (1/16) 14 ha (by norm_num)
  have h2 := eventually_power_log_bound (11/16) a (3*D) (1/16) 1 ha (by norm_num)
  have h3 := eventually_power_log_bound (1/2) a (2*|G|) (1/4) 0 (by linarith) (by norm_num)
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (32*C))
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually hw,ht.eventually h1,ht.eventually h2, ht.eventually h3,
    ht.eventually hL, eventually_ge_atTop (1:ℕ)] with x hw he1 he2 he3 hl hx
  intro H hlen hHx
  have hxpos : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hHr : (H:ℝ)≤x := by exact_mod_cast hHx
  have hnon := Nat.cast_nonneg (α:=ℝ) H
  have hL1 := (le_max_left _ _).trans hl
  have hLC := (le_max_right _ _).trans hl
  have hLp : 0<Real.log (x:ℝ) := by linarith
  have hLC4 : 32*C ≤ (Real.log (x:ℝ))^4 :=
    hLC.trans (by simpa using pow_le_pow_right₀ hL1 (by norm_num : 1≤4))
  have hlo : C/(Real.log (x:ℝ))^4 ≤ 1/32 :=
    (div_le_iff₀ (pow_pos hLp _)).mpr (by linarith)
  have hp := hw H hHr
  rw [GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi] at hp
  have he' := (abs_le.mp hp).1
  have e1 := he1.2
  have e2 := he2.2
  rw [pow_one] at e2
  have hroot : Real.sqrt ((x:ℝ)+H) ≤ 2*(x:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hxpos.le]⟩
  have hpower := hG ((x:ℝ)+H)
  have hh3 := he3.2
  simp only [pow_zero,mul_one] at hh3
  have hpp : G*Real.sqrt ((x:ℝ)+H) ≤ (H:ℝ)/4 := by
    calc
      _ ≤ |G| * (2*(x:ℝ)^(1/2:ℝ)) := mul_le_mul (le_abs_self _) hroot (Real.sqrt_nonneg _) (abs_nonneg _)
      _ ≤ _ := by linarith only [hh3,hlen]
  rw [←theta_nat_add_sub]
  have hxψ := Chebyshev.theta_le_psi (x:ℝ)
  nlinarith only [he',e1,e2,hpower,hpp,hxψ,hlen,hnon,
    mul_le_mul_of_nonneg_left hlo (show (0:ℝ)≤2*H by positivity)]

/-- Sum of log p log q over ordered prime pairs with the larger summand in
(x-2Y,x-Y] and x < p+q ≤ x+L. -/
def nearbyPairMass (x Y L : ℕ) : ℝ :=
  ∑ q ∈ Ioc (x-2*Y) (x-Y), primeLog q *
    ∑ p ∈ Ioc (x-q) (x-q+L), primeLog p

private theorem nonneg_primeLog (p : ℕ) : 0≤primeLog p := by
  unfold primeLog
  split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

theorem two_scale_mass (a : ℝ) (ha : (11/16:ℝ)<a) :
    ∃ N : ℕ, ∀ x Y L : ℕ, N ≤ x-2*Y → N ≤ Y → 3*Y ≤ x →
      (x:ℝ)^a ≤ (Y:ℝ) → ((2*Y:ℕ):ℝ)^a ≤ (L:ℝ) → L≤Y →
      (Y:ℝ)*L/4 ≤ nearbyPairMass x Y L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_floor a ha)
  refine ⟨N, ?_⟩
  intro x Y L hx hY h3 hpow hL hLY
  have ha0 : 0≤a := by linarith
  have hq := hN (x-2*Y) hx Y
    ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le x (2*Y)) ha0).trans hpow)
    (by omega)
  rw [show x-2*Y+Y=x-Y by omega] at hq
  have hin (q : ℕ) (hq : q∈Ioc (x-2*Y) (x-Y)) :
      (L:ℝ)/2 ≤ ∑ p ∈ Ioc (x-q) (x-q+L), primeLog p := by
    have hlo := (mem_Ioc.mp hq).1
    have hhi := (mem_Ioc.mp hq).2
    apply hN (x-q) (by omega) L _ (by omega)
    exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show x-q≤2*Y by omega)) ha0).trans hL
  calc
    (Y:ℝ)*L/4 ≤ (∑ q ∈ Ioc (x-2*Y) (x-Y), primeLog q)*((L:ℝ)/2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hq (show (0:ℝ)≤L by positivity)]
    _ = _ := Finset.sum_mul ..
    _ ≤ nearbyPairMass x Y L := sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hin q hq) (nonneg_primeLog q))

/-- With Y=ceil(x^a) and L=ceil((2Y)^a), all bounds are uniform in x.
The length L is bounded by (4^a+1)x^(a²). -/
theorem nested_window_mass (a : ℝ) (ha : (11/16:ℝ)<a) (ha1 : a<1) :
    ∀ᶠ x : ℕ in atTop,
      let Y := ⌈(x:ℝ)^a⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
      0<L ∧ L≤Y ∧ 3*Y≤x ∧ (L:ℝ) ≤ ((4:ℝ)^a+1)*(x:ℝ)^(a*a) ∧
        (Y:ℝ)*L/4 ≤ nearbyPairMass x Y L := by
  obtain ⟨N,hN⟩ := two_scale_mass a ha
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha0 : 0<a := by linarith
  have hg := (tendsto_rpow_atTop ha0).comp ht
  have h3 := ht.eventually (eventually_power_log_bound a 1 8 1 0 ha1 (by norm_num))
  have hshrink := eventually_power_log_bound a 1 ((2:ℝ)^a+1) 1 0 ha1 (by norm_num)
  have hYlim : Tendsto (fun x : ℕ => ⌈(x:ℝ)^a⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp hg
  filter_upwards [hg.eventually_ge_atTop (N:ℝ),h3,hYlim.eventually (ht.eventually hshrink),
    eventually_ge_atTop (max (2*N) 1)] with x hxlarge hxsmall hyshort hx0
  let Y := ⌈(x:ℝ)^a⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
  have hx1 : (1:ℝ)≤x := by exact_mod_cast (le_max_right _ _).trans hx0
  have hp := Real.one_le_rpow hx1 ha0.le
  have hYlower : (x:ℝ)^a ≤ (Y:ℝ) := Nat.le_ceil _
  have hYupper : (Y:ℝ) ≤ 2*(x:ℝ)^a := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg x) a)
    dsimp [Y]; linarith
  have hYN : N≤Y := by exact_mod_cast hxlarge.trans hYlower
  have hsm := hxsmall.2
  simp only [pow_zero,mul_one,Real.rpow_one,one_mul] at hsm
  have h4 : 4*Y≤x := by exact_mod_cast (show 4*(Y:ℝ)≤x by linarith only [hYupper,hsm])
  have hNX : 2*N≤x := (le_max_left _ _).trans hx0
  have hB : ((2*Y:ℕ):ℝ)^a ≤ (L:ℝ) := Nat.le_ceil _
  have hY1 : (1:ℝ)≤Y := hp.trans hYlower
  have hYnat : 0<Y := by exact_mod_cast (zero_lt_one.trans_le hY1)
  have hLbig : 0<L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hsh := hyshort.2
  simp only [pow_zero,mul_one,Real.rpow_one,one_mul] at hsh
  have hLY : L≤Y := by
    apply Nat.ceil_le.mpr
    change ((2*Y:ℕ):ℝ)^a ≤ (Y:ℝ)
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hnon := Real.rpow_nonneg (Nat.cast_nonneg Y) a
    nlinarith only [hsh,hnon]
  refine ⟨hLbig,hLY,by omega,?_,hN x Y L (by omega) hYN (by omega) hYlower hB hLY⟩
  have hup : ((2*Y:ℕ):ℝ)^a ≤ (4:ℝ)^a*(x:ℝ)^(a*a) := by
    rw [Real.rpow_mul (Nat.cast_nonneg _) a a, ←Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ ha0.le
    push_cast; linarith
  have hLupper := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (2*Y)) a)
  have h1 := Real.one_le_rpow hx1 (mul_nonneg ha0.le ha0.le)
  dsimp only [L] at *
  nlinarith only [hup,hLupper,h1]

/-- Fourier coefficients of the modulus square of the *normalized* length-2L
geometric sum. The argument d is the mismatch p+q-x. -/
def triangle (L : ℕ) (d : ℤ) : ℝ :=
  max 0 (2*(L:ℝ)-|((d:ℤ):ℝ)|)/(2*(L:ℝ))^2

def triangularPairMass (x Y L : ℕ) : ℝ :=
  ∑ q ∈ Ioc (x-2*Y) (x-Y), primeLog q * ∑ p ∈ Icc 0 (3*Y),
    primeLog p * triangle L ((p:ℤ)+q-x)

private theorem triangle_lower {x Y L : ℕ} (hL : 0<L) (hLY : L≤Y) (h3 : 3*Y≤x) :
    nearbyPairMass x Y L / (4*(L:ℝ)) ≤ triangularPairMass x Y L := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hpos : 0<4*(L:ℝ) := by positivity
  rw [div_eq_mul_inv]
  unfold nearbyPairMass triangularPairMass
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  have hlo := (mem_Ioc.mp hq).1
  have hhi := (mem_Ioc.mp hq).2
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (nonneg_primeLog q)
  have hs : Ioc (x-q) (x-q+L) ⊆ Icc 0 (3*Y) := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.zero_le _,by have hp' := (mem_Ioc.mp hp).2; omega⟩
  apply le_trans (sum_le_sum (g:=fun p => primeLog p*triangle L ((p:ℤ)+q-x)) ?_)
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (nonneg_primeLog _) (by unfold triangle; positivity)))
  intro p hp
  obtain ⟨hp0,hp1⟩ := mem_Ioc.mp hp
  have hd0 : (0:ℤ)≤(p:ℤ)+q-x := by omega
  have hd1 : (p:ℤ)+q-x≤(L:ℤ) := by omega
  apply mul_le_mul_of_nonneg_left _ (nonneg_primeLog _)
  unfold triangle
  have hdR : (0:ℝ) ≤ (((p:ℤ)+q-x:ℤ):ℝ) := by exact_mod_cast hd0
  have hdL : (((p:ℤ)+q-x:ℤ):ℝ) ≤ (L:ℝ) := by exact_mod_cast hd1
  rw [abs_of_nonneg hdR]
  have hm : (L:ℝ) ≤ max 0 (2*(L:ℝ)-(((p:ℤ)+q-x:ℤ):ℝ)) :=
    (show (L:ℝ)≤_ by linarith only [hdL]).trans (le_max_right _ _)
  calc
    _ = (L:ℝ)/(2*(L:ℝ))^2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right hm (sq_nonneg _)

/-- On a Fourier scale 1/L wider than 1/sqrt(x), the positive triangular
principal-arc model has a uniform floor for every target. -/
theorem triangular_model_below_sqrt :
    ∀ᶠ x : ℕ in atTop,
      let Y := ⌈(x:ℝ)^(7/10:ℝ)⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
      (L:ℝ) ≤ 5*(x:ℝ)^(49/100:ℝ) ∧ (Y:ℝ)/16 ≤ triangularPairMass x Y L := by
  filter_upwards [nested_window_mass (7/10) (by norm_num) (by norm_num)] with x h
  dsimp only at h ⊢
  let Y := ⌈(x:ℝ)^(7/10:ℝ)⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
  obtain ⟨hL,hLY,h3,hupper,hmass⟩ := h
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  constructor
  · have h4 := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) (by norm_num : (7/10:ℝ)≤1)
    rw [show (7/10:ℝ)*(7/10)=49/100 by norm_num] at hupper
    apply hupper.trans
    gcongr
    linarith
  · apply le_trans _ (triangle_lower (x:=x) (Y:=Y) (L:=L) hL hLY h3)
    apply (le_div_iff₀ (by positivity)).mpr
    convert hmass using 1; ring

/-- At least one actual even Goldbach number in every sufficiently large
interval (x,x+5x^(a²)] for every fixed 11/16<a<1. -/
theorem every_window_contains_goldbach (a : ℝ) (ha : (11/16:ℝ)<a) (ha1 : a<1) :
    ∀ᶠ x : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Even (p+q) ∧
      x < p+q ∧ ((p+q:ℕ):ℝ) ≤ (x:ℝ)+5*(x:ℝ)^(a*a) := by
  have ha0 : 0<a := by linarith
  have ht := (tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [nested_window_mass a ha ha1,ht.eventually_ge_atTop 3] with x h hx
  let Y := ⌈(x:ℝ)^a⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
  obtain ⟨hL,hLY,h3,hupper,hmass⟩ := h
  have hY3 : 3≤Y := by exact_mod_cast (hx.trans (Nat.le_ceil _))
  have hr : 0 < nearbyPairMass x Y L :=
    (show 0<(Y:ℝ)*L/4 by positivity).trans_le hmass
  obtain ⟨q,hq,hpos⟩ := (sum_pos_iff_of_nonneg (fun q _ =>
    mul_nonneg (nonneg_primeLog q) (sum_nonneg (fun p _ => nonneg_primeLog p)))).mp hr
  have hqprime : q.Prime := by
    by_contra hn
    simp [primeLog, hn] at hpos
  have hinner : 0 < ∑ p ∈ Ioc (x-q) (x-q+L), primeLog p := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (nonneg_primeLog q) hle)) hpos
  obtain ⟨p,hp,hpl⟩ := (sum_pos_iff_of_nonneg (fun p _ => nonneg_primeLog p)).mp hinner
  have hpprime : p.Prime := by
    by_contra hn
    simp [primeLog,hn] at hpl
  obtain ⟨hql,hqr⟩ := mem_Ioc.mp hq
  obtain ⟨hpl,hpr⟩ := mem_Ioc.mp hp
  change 3*Y≤x at h3
  have hs : x<p+q := by omega
  have hu : p+q≤x+L := by omega
  refine ⟨p,q,hpprime,hqprime,(hpprime.odd_of_ne_two (by omega)).add_odd
    (hqprime.odd_of_ne_two (by omega)),hs,?_⟩
  have h4 := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) ha1.le
  have hbound : (L:ℝ) ≤ 5*(x:ℝ)^(a*a) :=
    hupper.trans (mul_le_mul_of_nonneg_right (by linarith only [h4]) (by positivity))
  have hcast : ((p+q:ℕ):ℝ) ≤ (x:ℝ)+L := by exact_mod_cast hu
  linarith only [hcast,hbound]

/-- The two prime supports are fixed at the left endpoint x for the whole
window of coefficients. Only the mismatch in the triangular weight varies. -/
def fixedTriangularMass (x Y L j : ℕ) : ℝ :=
  ∑ q ∈ Icc (x-2*Y) x, primeLog q * ∑ p ∈ Icc 0 (3*Y),
    primeLog p * triangle L ((p:ℤ)+q-(x+j:ℕ))

theorem fixed_block_floor (a : ℝ) (ha : (11/16:ℝ)<a) :
    ∃ N : ℕ, ∀ x Y L : ℕ, N ≤ x-2*Y → N ≤ Y → 3*Y ≤ x →
      ((x+Y:ℕ):ℝ)^a ≤ (Y:ℝ) → ((2*Y:ℕ):ℝ)^a ≤ (L:ℝ) → 0<L → L≤Y →
      ∀ j≤Y, (Y:ℝ)/16 ≤ fixedTriangularMass x Y L j := by
  obtain ⟨N,hN⟩ := two_scale_mass a ha
  refine ⟨N, ?_⟩
  intro x Y L hx hYN h3 hy hl hL hLY j hj
  have h3' : 3*Y≤x+j := by omega
  have hlen : ((x+j:ℕ):ℝ)^a ≤ Y :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.add_le_add_left hj x)) (by linarith : 0≤a)).trans hy
  have hm := hN (x+j) Y L (by omega) hYN h3' hlen hl hLY
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  calc
    (Y:ℝ)/16 ≤ nearbyPairMass (x+j) Y L/(4*(L:ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      convert hm using 1; ring
    _ ≤ triangularPairMass (x+j) Y L := triangle_lower hL hLY h3'
    _ ≤ fixedTriangularMass x Y L j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hq
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro q _ _
        exact mul_nonneg (nonneg_primeLog _) (sum_nonneg (fun p _ =>
          mul_nonneg (nonneg_primeLog _) (by unfold triangle; positivity)))

end
end GoldbachBalancedShortPrimes

/-! A period-two Fourier averaging multiplier for the two principal arcs. -/
namespace GoldbachAsymmetricBox
open Finset MeasureTheory GoldbachDyadicBridge GoldbachBalancedShortPrimes
open scoped BigOperators
noncomputable section

def wave (k : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*(k:ℝ)*t : ℝ):ℂ))

private theorem wave_add (m n : ℤ) (t : ℝ) : wave (m+n) t = wave m t*wave n t := by
  unfold wave; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖=1 := Complex.norm_exp_I_mul_ofReal _

private theorem integral_wave (k : ℤ) :
    (∫ t in (0:ℝ)..1, wave k t) = if k=0 then 1 else 0 := by
  by_cases hk : k=0
  · subst k; simp [wave]
  · rw [ite_eq_right hk]
    let z : ℂ := (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
    have hz : z≠0 := by
      dsimp [z]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (t : ℝ) : wave k t = Complex.exp (z*t) := by unfold wave z; congr 1; push_cast; ring
    simp_rw [he]
    rw [integral_exp_mul_complex hz]
    simp [z,Complex.exp_int_mul_two_pi_mul_I]

/-- Evaluation of the finite Fourier polynomial for the two fixed prime blocks. -/
def primeSum (S : Finset ℕ) (t : ℝ) : ℂ := ∑ p ∈ S, (primeLog p:ℂ)*wave p t

def productCoeff (P Q : Finset ℕ) (n : ℕ) (t : ℝ) : ℂ :=
  primeSum P t * primeSum Q t * wave (-(n:ℤ)) t

private theorem sum_product (P Q : Finset ℕ) (n : ℕ) (t : ℝ) :
    productCoeff P Q n t = ∑ q ∈ Q, ∑ p ∈ P,
      ((primeLog q*primeLog p:ℝ):ℂ)*wave ((p:ℤ)+q-n) t := by
  unfold productCoeff primeSum
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro q hq
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl; intro p hp
  rw [sub_eq_add_neg,wave_add,wave_add,Complex.ofReal_mul]; ring

/-- A one-sided average in physical space has a complex multiplier. Its
modulus and its distance from 1 are the two quantities used by local Bessel. -/
def evenBox (L : ℕ) (t : ℝ) : ℂ :=
  ((L:ℂ))⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) t

theorem evenBox_norm {L : ℕ} (hL : 0<L) (t : ℝ) : ‖evenBox L t‖≤1 := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  rw [evenBox,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ r ∈ range L, ‖wave (-(2*((r+1:ℕ):ℤ))) t‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ = 1 := by simp [wave_norm,hL.ne']

theorem evenBox_flat {L : ℕ} (hL : 0<L) (k : ℤ) (t : ℝ) :
    ‖evenBox L t-1‖ ≤ 4*Real.pi*(L:ℝ)*|t-(k:ℝ)/2| := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  let u := t-(k:ℝ)/2
  have hp (r : ℕ) :
      wave (-(2*((r+1:ℕ):ℤ))) t = wave (-(2*((r+1:ℕ):ℤ))) u := by
    let m : ℤ := -((r+1:ℕ):ℤ)*k
    have hh : Complex.I*((2*Real.pi*((-(2*((r+1:ℕ):ℤ)):ℤ):ℝ)*t:ℝ):ℂ) =
        Complex.I*((2*Real.pi*((-(2*((r+1:ℕ):ℤ)):ℤ):ℝ)*u:ℝ):ℂ) +
        (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by dsimp [u,m]; push_cast; ring
    simp only [wave, hh,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have he : evenBox L t-1 = (L:ℂ)⁻¹ * ∑ r ∈ range L, (wave (-(2*((r+1:ℕ):ℤ))) u-1) := by
    simp only [evenBox,hp,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,mul_sub,
      inv_mul_cancel₀ (by exact_mod_cast hL.ne' : (L:ℂ)≠0)]
  have hterm (r : ℕ) (hr : r∈range L) :
      ‖wave (-(2*((r+1:ℕ):ℤ))) u-1‖ ≤ 4*Real.pi*(L:ℝ)*|u| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*((-(2*((r+1:ℕ):ℤ)):ℤ):ℝ)*u)
    change ‖wave (-(2*((r+1:ℕ):ℤ))) u-1‖ ≤ _ at h
    have hcast : ((r+1:ℕ):ℝ) ≤ L := by exact_mod_cast (mem_range.mp hr)
    apply h.trans
    simp only [Real.norm_eq_abs,abs_mul,Int.cast_neg,Int.cast_mul,
      Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (r+1) : (0:ℝ)≤(r+1:ℕ)),
      abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast at *
    rw [abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcast (by positivity : (0:ℝ)≤4*Real.pi)) (abs_nonneg u)]
  rw [he,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ r ∈ range L, ‖wave (-(2*((r+1:ℕ):ℤ))) u-1‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ (L:ℝ)⁻¹ * ∑ _r ∈ range L, (4*Real.pi*(L:ℝ)*|u|) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = _ := by simp [u]; field_simp

def mass (P Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, ∑ p ∈ P, if p+q=n then primeLog q*primeLog p else 0

theorem actual_coefficient (P Q : Finset ℕ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, productCoeff P Q n t) = (mass P Q n:ℂ) := by
  simp_rw [sum_product]
  have hcont (q p : ℕ) : Continuous (fun t =>
    ((primeLog q*primeLog p:ℝ):ℂ)*wave ((p:ℤ)+q-n) t) := by unfold wave; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun q _ =>
       (continuous_finsetSum _ (fun p _ => hcont q p)).intervalIntegrable _ _)]
  unfold mass
  push_cast
  apply sum_congr rfl; intro q hq
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable; unfold wave; fun_prop)]
  apply sum_congr rfl; intro p hp
  rw [intervalIntegral.integral_const_mul,integral_wave]
  by_cases h : p+q=n
  · have he : (p:ℤ)+q-n=0 := by omega
    simp [he,h]
  · have he : (p:ℤ)+q-n≠0 := by omega
    simp [he,h]

theorem box_coefficient (P Q : Finset ℕ) (n L : ℕ) :
    (∫ t in (0:ℝ)..1, evenBox L t * productCoeff P Q n t) =
      (((L:ℝ)⁻¹*∑ r ∈ range L, mass P Q (n+2*(r+1)) : ℝ):ℂ) := by
  have hpt (t : ℝ) : evenBox L t * productCoeff P Q n t =
      (L:ℂ)⁻¹*∑ r ∈ range L, productCoeff P Q (n+2*(r+1)) t := by
    unfold evenBox
    rw [mul_assoc, sum_mul]
    congr 1; apply sum_congr rfl; intro r hr
    unfold productCoeff
    rw [show (-(↑(n+2*(r+1)):ℤ)) = (-(2*((r+1:ℕ):ℤ))) + (-(n:ℤ)) by omega,wave_add]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun r _ => by
    apply Continuous.intervalIntegrable
    unfold productCoeff primeSum wave
    fun_prop)]
  simp_rw [actual_coefficient]
  simp

private theorem wt_nonneg (n : ℕ) : 0≤primeLog n := by
  unfold primeLog; split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

private theorem mask_nonneg (p q n : ℕ) : 0 ≤ (if p+q=n then primeLog q*primeLog p else 0) := by
  split <;> first | exact mul_nonneg (wt_nonneg _) (wt_nonneg _) | exact le_rfl

/-- An actual even coefficient sees a positive principal model with both
prime supports fixed independently of that coefficient. -/
theorem even_box_floor (a : ℝ) (ha : (11/16:ℝ)<a) :
    ∃ N : ℕ, ∀ x Y L : ℕ, N≤x-2*Y → N≤Y → 3*Y≤x →
      ((x+Y:ℕ):ℝ)^a ≤ (Y:ℝ) → ((2*Y:ℕ):ℝ)^a ≤ (L:ℝ) → 0<L → L≤Y →
      ∀ j≤Y, Even (x+j) →
      (Y:ℝ)/4 ≤ (∫ t in (0:ℝ)..1, evenBox L t *
        productCoeff (Icc 0 (3*Y)) (Icc (x-2*Y) x) (x+j) t).re := by
  obtain ⟨N,hN⟩ := two_scale_mass a ha
  refine ⟨max N 3, ?_⟩
  intro x Y L hx hY h3 hpY hpL hL hLY j hj he
  let n := x+j
  have hn : n=x+j := rfl
  have h3n : 3*Y≤n := by omega
  have hNY : N≤Y := (le_max_left _ _).trans hY
  have hY3 : 3≤Y := (le_max_right _ _).trans hY
  have hNX : N≤x-2*Y := (le_max_left _ _).trans hx
  have hnY : (n:ℝ)^a≤Y :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n≤x+Y by omega)) (by linarith : 0≤a)).trans hpY
  have hmass := hN n Y L (by omega) hNY h3n hnY hpL hLY
  let P := Icc 0 (3*Y)
  let Q := Icc (x-2*Y) x
  let w (q p r : ℕ) := if p+q=n+2*(r+1) then primeLog q*primeLog p else 0
  have hswap : ∑ r ∈ range L, mass P Q (n+2*(r+1)) =
      ∑ q ∈ Q, ∑ p ∈ P, ∑ r ∈ range L, w q p r := by
    unfold mass w
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_comm]
  have hnQ : Ioc (n-2*Y) (n-Y) ⊆ Q := by
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hq
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcmp : nearbyPairMass n Y L ≤ ∑ r ∈ range L, mass P Q (n+2*(r+1)) := by
    rw [hswap]; unfold nearbyPairMass
    apply le_trans (sum_le_sum (g:=fun q => ∑ p ∈ P, ∑ r ∈ range L, w q p r) ?_)
      (sum_le_sum_of_subset_of_nonneg hnQ (fun q _ _ => sum_nonneg (fun p _ => sum_nonneg
        (fun r _ => mask_nonneg p q _))))
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hq
    rw [mul_sum]
    have hin : Ioc (n-q) (n-q+L) ⊆ P := by
      intro p hp
      obtain ⟨hpl,hpr⟩ := mem_Ioc.mp hp
      exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
    apply le_trans (sum_le_sum (g:=fun p => ∑ r ∈ range L, w q p r) ?_)
      (sum_le_sum_of_subset_of_nonneg hin (fun p _ _ => sum_nonneg (fun r _ => mask_nonneg p q _)))
    intro p hp
    obtain ⟨hpl,hpr⟩ := mem_Ioc.mp hp
    by_cases pp : p.Prime; swap
    · rw [show primeLog p=0 by simp [primeLog,pp],mul_zero]
      exact sum_nonneg (fun r _ => mask_nonneg p q _)
    by_cases pq : q.Prime; swap
    · rw [show primeLog q=0 by simp [primeLog,pq],zero_mul]
      exact sum_nonneg (fun r _ => mask_nonneg p q _)
    obtain ⟨b,hb⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨c,hc⟩ := pq.odd_of_ne_two (by omega)
    obtain ⟨d,hd⟩ := he
    let r := (p+q-n)/2-1
    have hr : r∈range L := mem_range.mpr (by dsimp only [r]; omega)
    have heq : p+q=n+2*(r+1) := by dsimp only [r]; omega
    calc
      primeLog q*primeLog p = w q p r := by simp [w,heq]
      _ ≤ _ := single_le_sum (f:=w q p) (fun s _ => mask_nonneg p q (n+2*(s+1))) hr
  rw [box_coefficient,Complex.ofReal_re]
  change (Y:ℝ)/4 ≤ (L:ℝ)⁻¹*∑ r ∈ range L, mass P Q (n+2*(r+1))
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)).mpr
  linarith only [hmass.trans hcmp]

/-- In a square-root window choose one polynomial, one prime block, and one
averaging length for every coefficient. The multiplier has a power-sized
flatness error on bands about the integers and the half-integers. -/
theorem square_window_principal_model :
    ∀ᶠ x : ℕ in Filter.atTop,
      let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
      (∀ j≤x.sqrt, Even (x+j) → (Y:ℝ)/4 ≤ (∫ t in (0:ℝ)..1, evenBox L t *
        productCoeff (Icc 0 (3*Y)) (Icc (x-2*Y) x) (x+j) t).re) ∧
      (∀ k : ℤ, ∀ t : ℝ, |t-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ) →
        ‖evenBox L t-1‖ ≤ (x:ℝ)^(-1/200:ℝ)) := by
  obtain ⟨N,hN⟩ := even_box_floor (7/10) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hd : Filter.Tendsto (fun x:ℕ => 2*x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b,fun x hx => by omega⟩)
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/10)).comp ht).comp hd
  have hsm := ht.eventually (GoldbachOC103.eventually_power_log_bound (7/10) 1 16 1 0 (by norm_num) (by norm_num))
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400)).comp ht
  filter_upwards [hd.eventually (nested_window_mass (7/10) (by norm_num) (by norm_num)),
    hg.eventually_ge_atTop (N:ℝ),hsm,hc.eventually_ge_atTop (40*Real.pi),
    Filter.eventually_ge_atTop (max (2*N) 1)] with x hnest hNp hsm hc hx
  let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
  obtain ⟨hL,hLY,_,hup,_⟩ := hnest
  have hx1 : (1:ℝ)≤x := by exact_mod_cast (le_max_right _ _).trans hx
  have hxp : (0:ℝ)<x := zero_lt_one.trans_le hx1
  have hN2 : 2*N≤x := (le_max_left _ _).trans hx
  have hy := Nat.le_ceil (((2*x:ℕ):ℝ)^(7/10:ℝ))
  change ((2*x:ℕ):ℝ)^(7/10:ℝ) ≤ (Y:ℝ) at hy
  have hNY : N≤Y := by exact_mod_cast hNp.trans hy
  have hY1 := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤7/10)
  have hr (b : ℝ) (hb : b≤1) : ((2*x:ℕ):ℝ)^b ≤ 2*(x:ℝ)^b := by
    push_cast; rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hb) (by positivity)
  have hyl : (Y:ℝ) < ((2*x:ℕ):ℝ)^(7/10:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : 4*Y≤x := by
    have hs := hsm.2
    simp only [pow_zero,mul_one,one_mul,Real.rpow_one] at hs
    exact_mod_cast (show 4*(Y:ℝ)≤x by linarith only [hyl,hr (7/10) (by norm_num),hY1,hs])
  have hy' : ((x+Y:ℕ):ℝ)^(7/10:ℝ) ≤ Y :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show x+Y≤2*x by omega)) (by norm_num)).trans hy
  have hJ : x.sqrt≤Y := by
    have h1 : (x.sqrt:ℝ)≤Real.sqrt (x:ℝ) := by exact Real.nat_sqrt_le_real_sqrt
    rw [Real.sqrt_eq_rpow] at h1
    exact_mod_cast h1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/2:ℝ)≤7/10)).trans
      ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show x≤2*x by omega)) (by norm_num : (0:ℝ)≤7/10)).trans hy))
  constructor
  · intro j hj he
    exact hN x Y L (by omega) hNY (by omega) hy' (Nat.le_ceil _) hL hLY j (hj.trans hJ) he
  · intro k t ht'
    have hu : (L:ℝ)≤10*(x:ℝ)^(49/100:ℝ) := by
      rw [show (7/10:ℝ)*(7/10)=49/100 by norm_num] at hup
      have h4a := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) (by norm_num : (7/10:ℝ)≤1)
      exact hup.trans ((mul_le_mul_of_nonneg_right (by linarith only [h4a] : (4:ℝ)^(7/10:ℝ)+1≤5) (by positivity)).trans (by
        linarith only [hr (49/100) (by norm_num)]))
    calc
      ‖evenBox L t-1‖ ≤ 4*Real.pi*(L:ℝ)*|t-(k:ℝ)/2| := evenBox_flat hL k t
      _ ≤ (40*Real.pi)*((x:ℝ)^(49/100:ℝ)*(x:ℝ)^(-199/400:ℝ)) := by
        calc
          _ ≤ 4*Real.pi*(10*(x:ℝ)^(49/100:ℝ))*(x:ℝ)^(-199/400:ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) ht' (abs_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ (x:ℝ)^(1/400:ℝ)*((x:ℝ)^(49/100:ℝ)*(x:ℝ)^(-199/400:ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [←Real.rpow_add hxp,←Real.rpow_add hxp]; norm_num

private theorem conjugate_wave (k : ℤ) (t : ℝ) : (starRingEnd ℂ) (wave k t)=wave (-k) t := by
  unfold wave; rw [←Complex.exp_conj]; congr 1; simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Int.cast_neg]; push_cast; ring

theorem primeSum_energy (P : Finset ℕ) :
    (∫ t in (0:ℝ)..1, ‖primeSum P t‖^2) = ∑ p ∈ P, (primeLog p)^2 := by
  have hpoint (t : ℝ) : ((‖primeSum P t‖^2:ℝ):ℂ) =
      ∑ q ∈ P, ∑ p ∈ P, ((primeLog p:ℂ)*(primeLog q:ℂ))*wave ((p:ℤ)-q) t := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    unfold primeSum
    rw [map_sum,Finset.mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    rw [map_mul,Complex.conj_ofReal,conjugate_wave,sum_mul]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sub_eq_add_neg,wave_add]; ring
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun q _ => by apply Continuous.intervalIntegrable; unfold wave; fun_prop)]
  push_cast
  apply sum_congr rfl; intro q hq
  rw [intervalIntegral.integral_finsetSum (fun p _ => by apply Continuous.intervalIntegrable; unfold wave; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul,integral_wave]
  rw [sum_eq_single q]
  · simp [pow_two]
  · intro p _ hp
    simp [show (p:ℤ)-q ≠ 0 by omega]
  · exact fun h => False.elim (h hq)

def bands (x : ℕ) : Set ℝ := ⋃ k : ℤ,
  {t : ℝ | |t-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)}

theorem bands_measurable (x : ℕ) : MeasurableSet (bands x) := by
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_le (by fun_prop) measurable_const

private theorem residual_norm {x L : ℕ} (P Q : Finset ℕ) (n : ℕ) (ε : ℝ) (hε : 0≤ε)
    (hmask : ∀ t∈bands x, ‖evenBox L t-1‖≤ε) :
    ‖∫ t in (0:ℝ)..1, (bands x).indicator (fun u =>
         (1-evenBox L u)*productCoeff P Q n u) t‖ ≤
      ε/2*((∑ p ∈ P, (primeLog p)^2)+(∑ q ∈ Q, (primeLog q)^2)) := by
  let F := fun t => (1-evenBox L t)*productCoeff P Q n t
  have hF : Continuous F := by unfold F evenBox productCoeff primeSum wave; fun_prop
  have hcont (S : Finset ℕ) : Continuous (fun t => ‖primeSum S t‖^2) := by unfold primeSum wave; fun_prop
  have hm : IntervalIntegrable ((bands x).indicator F) volume 0 1 :=
    ⟨(hF.intervalIntegrable 0 1).1.indicator (bands_measurable x),(hF.intervalIntegrable 0 1).2.indicator (bands_measurable x)⟩
  have hp (t : ℝ) : ‖(bands x).indicator F t‖ ≤ ε/2*(‖primeSum P t‖^2+‖primeSum Q t‖^2) := by
    by_cases ht : t ∈ bands x
    · rw [Set.indicator_of_mem ht]; dsimp [F,productCoeff]
      rw [norm_mul,norm_mul,norm_mul,wave_norm,mul_one,norm_sub_rev]
      have h := mul_le_mul_of_nonneg_right (hmask t ht) (mul_nonneg (norm_nonneg (primeSum P t)) (norm_nonneg (primeSum Q t)))
      nlinarith only [h,mul_nonneg hε (sq_nonneg (‖primeSum P t‖-‖primeSum Q t‖))]
    · rw [Set.indicator_of_notMem ht,norm_zero]; positivity
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖(bands x).indicator F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, ε/2*(‖primeSum P t‖^2+‖primeSum Q t‖^2) :=
      intervalIntegral.integral_mono (by norm_num) hm.norm
        (((hcont P).add (hcont Q)).intervalIntegrable 0 1 |>.const_mul _) hp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hcont P).intervalIntegrable _ _)
        ((hcont Q).intervalIntegrable _ _),primeSum_energy,primeSum_energy]

theorem block_energy {x Y : ℕ} (hx : 3≤x) (hy : 1≤Y) (hY : Y≤2*x) :
    (∑ p ∈ Icc 0 (3*Y), (primeLog p)^2) + (∑ q ∈ Icc (x-2*Y) x, (primeLog q)^2)
      ≤ 63*(Y:ℝ)*(Real.log (x:ℝ))^2 := by
  have hL := Real.log_natCast_nonneg x
  have hwt (p : ℕ) (hpx : p≤6*x) : (primeLog p)^2 ≤ (3*Real.log (x:ℝ))^2 := by
    by_cases hp : p.Prime
    · have hcube : 6*x≤x^3 := by nlinarith [Nat.mul_le_mul_left x (show 6≤x*x by nlinarith)]
      have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<p)
        (show (p:ℝ)≤(x:ℝ)^3 by exact_mod_cast hpx.trans hcube)
      rw [Real.log_pow] at hlog
      simpa only [primeLog,ite_eq_left hp] using
        (pow_le_pow_left₀ (Real.log_natCast_nonneg p) (show Real.log (p:ℝ)≤3*Real.log x by simpa using hlog) 2)
    · simpa [primeLog,hp] using sq_nonneg (3*Real.log (x:ℝ))
  have hs (S : Finset ℕ) (hS : ∀p∈S,p≤6*x) :
      ∑ p ∈ S, (primeLog p)^2 ≤ (S.card:ℝ)*(3*Real.log (x:ℝ))^2 := by
    simpa using (sum_le_sum (g:=fun _ => (3*Real.log (x:ℝ))^2) fun p hp => hwt p (hS p hp))
  have hp := hs (Icc 0 (3*Y)) (fun p hp => by have h := (mem_Icc.mp hp).2; omega)
  have hq := hs (Icc (x-2*Y) x) (fun p hp => by have h := (mem_Icc.mp hp).2; omega)
  have hc : (Icc 0 (3*Y)).card+(Icc (x-2*Y) x).card ≤ 7*Y := by simp only [Nat.card_Icc]; omega
  have hc' : ((Icc 0 (3*Y)).card:ℝ)+((Icc (x-2*Y) x).card:ℝ)≤7*(Y:ℝ) := by exact_mod_cast hc
  nlinarith only [hp,hq,mul_le_mul_of_nonneg_right hc' (sq_nonneg (3*Real.log (x:ℝ)))]

/-- Entire bands around q=1 and q=2 cost o(Y) in the residual, simultaneously
for every coefficient. Their width is x^(-199/400), larger than 1/sqrt(x). -/
theorem principal_residual_small :
    ∀ᶠ x : ℕ in Filter.atTop,
      let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
      ∀ n : ℕ, ‖∫ t in (0:ℝ)..1, (bands x).indicator (fun u =>
         (1-evenBox L u)*productCoeff (Icc 0 (3*Y)) (Icc (x-2*Y) x) n u) t‖ ≤ (Y:ℝ)/8 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := ht.eventually (GoldbachOC103.eventually_power_log_bound 0 (1/200) 252 1 2 (by norm_num) (by norm_num))
  filter_upwards [square_window_principal_model,hlog,Filter.eventually_ge_atTop (3:ℕ)] with x hM hlog hx
  let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
  have hX : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have h₂ : (1:ℝ)≤((2*x:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤2*x)
  have hY1 : 1≤Y := by exact_mod_cast ((Real.one_le_rpow h₂ (by norm_num : (0:ℝ)≤7/10)).trans (Nat.le_ceil _))
  have hY2 : Y≤2*x := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le h₂ (by norm_num))
  have hbudget := block_energy hx hY1 hY2
  have hl := hlog.2
  simp only [Real.rpow_zero,mul_one,one_mul] at hl
  have hpot := Real.rpow_pos_of_pos hX (1/200:ℝ)
  dsimp only
  intro n
  have hmask (t : ℝ) (ht : t∈bands x) : ‖evenBox L t-1‖ ≤ (x:ℝ)^(-1/200:ℝ) := by
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ht
    exact hM.2 k t hk
  apply (residual_norm _ _ n _ (by positivity) hmask).trans
  apply (mul_le_mul_of_nonneg_left hbudget (by positivity : 0≤(x:ℝ)^(-1/200:ℝ)/2)).trans
  rw [show (-1/200:ℝ)=-(1/200) by norm_num,Real.rpow_neg hX.le]
  calc
    _ = (63*(Y:ℝ)*(Real.log (x:ℝ))^2/2)/(x:ℝ)^(1/200:ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hpot).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg Y : (0:ℝ)≤Y)])

private theorem zero_mass {P Q : Finset ℕ} {n : ℕ}
    (hn : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) : mass P Q n=0 := by
  apply sum_eq_zero; intro q hq
  apply sum_eq_zero; intro p hp
  by_cases he : p+q=n
  · by_cases hpp : p.Prime
    · have hqq : ¬q.Prime := fun h => hn ⟨p,q,hpp,h,he⟩
      simp [he,primeLog,hqq]
    · simp [he,primeLog,hpp]
  · simp [he]

/-- A genuine even Goldbach miss forces a negative contribution away from
both small-denominator bands, after subtracting the explicit positive model.
This is uniform over all square-root windows. -/
theorem actual_miss_away_from_principal :
    ∀ᶠ x : ℕ in Filter.atTop,
      let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
      ∀ j≤x.sqrt, Even (x+j) → (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=x+j) →
      (∫ t in (0:ℝ)..1, (bands x)ᶜ.indicator (fun u => (1-evenBox L u)*
        productCoeff (Icc 0 (3*Y)) (Icc (x-2*Y) x) (x+j) u) t).re ≤ -(Y:ℝ)/8 := by
  filter_upwards [square_window_principal_model,principal_residual_small] with x hpos hsmall
  let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
  dsimp only
  intro j hj he hmiss
  let P := Icc 0 (3*Y)
  let Q := Icc (x-2*Y) x
  let F := productCoeff P Q (x+j)
  let G := fun t => (1-evenBox L t)*F t
  have hcF : Continuous F := by unfold F productCoeff primeSum wave; fun_prop
  have hcK : Continuous (evenBox L) := by unfold evenBox wave; fun_prop
  have hcG : Continuous G := (continuous_const.sub hcK).mul hcF
  have hiG := hcG.intervalIntegrable (μ:=volume) 0 1
  have hM := bands_measurable x
  have hiA : IntervalIntegrable ((bands x).indicator G) volume 0 1 := ⟨hiG.1.indicator hM,hiG.2.indicator hM⟩
  have hiC : IntervalIntegrable ((bands x)ᶜ.indicator G) volume 0 1 := ⟨hiG.1.indicator hM.compl,hiG.2.indicator hM.compl⟩
  have heq : (∫ t in (0:ℝ)..1, F t) =
      (∫ t in (0:ℝ)..1, evenBox L t*F t) +
        ((∫ t in (0:ℝ)..1, (bands x).indicator G t)+(∫ t in (0:ℝ)..1, (bands x)ᶜ.indicator G t)) := by
    rw [←intervalIntegral.integral_add hiA hiC]
    rw [←intervalIntegral.integral_add (f:=fun t => evenBox L t*F t)
      (g:=fun t => (bands x).indicator G t+(bands x)ᶜ.indicator G t)
      ((hcK.mul hcF).intervalIntegrable _ _) (hiA.add hiC)]
    apply intervalIntegral.integral_congr; intro t _
    by_cases ht : t∈bands x <;> simp [G,ht] <;> ring
  have hz : (∫ t in (0:ℝ)..1, F t)=0 := by rw [show F=productCoeff P Q (x+j) by rfl,actual_coefficient,zero_mass hmiss]; simp
  rw [hz] at heq
  have h := congrArg Complex.re heq
  simp only [Complex.zero_re,Complex.add_re] at h
  have hs := (abs_le.mp (Complex.abs_re_le_norm (∫ t in (0:ℝ)..1, (bands x).indicator G t))).1
  have hm := hpos.1 j hj he
  change (Y:ℝ)/4 ≤ (∫ t in (0:ℝ)..1, evenBox L t*F t).re at hm
  have hb := hsmall (x+j)
  change ‖∫ t in (0:ℝ)..1, (bands x).indicator G t‖ ≤ (Y:ℝ)/8 at hb
  change (∫ t in (0:ℝ)..1, (bands x)ᶜ.indicator G t).re ≤ -(Y:ℝ)/8
  linarith only [h,hs,hm,hb]

end
end GoldbachAsymmetricBox

/-! The ordinary polynomial minor arcs and the principal bands can be handled
at the same block scale. The cutoff exponent is chosen with strict slack at
both boundaries, using the unconditional Vaughan inputs of DeepPrimeMovingDiagonal. -/
namespace GoldbachAsymmetricMedium
open Finset Filter MeasureTheory GoldbachDyadicBridge GoldbachAsymmetricBox
open scoped BigOperators Topology Classical
noncomputable section

def cutoff (M : ℕ) := ⌈(M:ℝ)^(23/80:ℝ)⌉₊

def arcs (M : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1≤q ∧ q≤cutoff M ∧ a≤q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ (cutoff M:ℝ)/((q:ℝ)*M)}

theorem minor_sup :
    ∀ᶠ M : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, t∉arcs M →
      ‖primeSum (Icc 0 M) t‖ ≤ 50000*(Real.log M)^4*(M:ℝ)^(137/160:ℝ) := by
  filter_upwards [OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with M hv hL hM
  intro t ht hout
  let P := cutoff M
  have hx : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have hx1 : (1:ℝ)≤M := by exact_mod_cast (by omega : 1≤M)
  have hP0 : (M:ℝ)^(23/80:ℝ) ≤ (P:ℝ) := Nat.le_ceil _
  have hP : 1≤P := by exact_mod_cast ((Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤23/80)).trans hP0)
  have hPM : P≤M := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  obtain ⟨q,a,hl,hh,ha,hcop,he⟩ := GBMoving.minor_approximant P M t hP hPM ht hout
  have hq : 0<q := by omega
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hsec : |t-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply he.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hh) hqr.le
  have hqM : q≤M := hh.trans (Nat.div_le_self _ _)
  have hhigh : (q:ℝ)≤(M:ℝ)/P :=
    (le_div_iff₀ hPr).mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hP).mp hh)
  have hroot : (M:ℝ)^(23/160:ℝ)≤Real.sqrt (P:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rwa [←Real.rpow_mul_natCast hx.le,show (23/160:ℝ)*(2:ℕ)=23/80 by norm_num]
  obtain ⟨hleft,hright⟩ := GBMoving.vaughan_denominator_terms hx (Real.rpow_pos_of_pos hx (23/160:ℝ))
    hPr hroot (by exact_mod_cast hl.le) hhigh
  have hid : (M:ℝ)/(M:ℝ)^(23/160:ℝ) = (M:ℝ)^(137/160:ℝ) := by
    nth_rw 1 [←Real.rpow_one (M:ℝ)]
    rw [←Real.rpow_sub hx]; norm_num
  rw [hid] at hleft hright
  have hmid := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/5:ℝ)≤137/160)
  have hsum := hv t (a:ℤ) q hq hcop.isCoprime (by simpa using hsec) hqM
  rw [←GBMoving.sum_vaughan_eq] at hsum
  have henv : OAI.Problem337.Vaughan.approximationEnvelope M q ≤ 3*(M:ℝ)^(137/160:ℝ) := by
    unfold OAI.Problem337.Vaughan.approximationEnvelope
    linarith only [hleft,hmid,hright]
  have hV := hsum.trans (mul_le_mul_of_nonneg_left henv (by positivity))
  have heq (k : ℕ) : GoldbachTransitionSquare.phase ((k:ℝ)*t) = wave k t := by
    unfold GoldbachTransitionSquare.phase wave; congr 1; push_cast; ring
  have hprime : GoldbachTransitionSquare.fourierSum M primeLog t = primeSum (Icc 0 M) t := by
    unfold GoldbachTransitionSquare.fourierSum primeSum
    simp only [Nat.range_succ_eq_Icc_zero,heq]
  have hres : ‖GoldbachTransitionSquare.fourierSum M ArithmeticFunction.vonMangoldt t -
      GoldbachTransitionSquare.fourierSum M primeLog t‖ ≤ 2*Real.sqrt M*Real.log M := by
    simpa only [GoldbachTransitionSquare.fourierSum,GoldbachTransitionSquare.phase,primeLog,←sum_sub_distrib,
      ←sub_mul,←Complex.ofReal_sub] using GBMoving.mangoldt_pointwise_bridge M (by omega) t
  have hsqrt : Real.sqrt M ≤ (M:ℝ)^(137/160:ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hl4 : Real.log M ≤ (Real.log M)^4 := by simpa using pow_le_pow_right₀ hL (by norm_num : 1≤4)
  have herr := mul_le_mul hsqrt hl4 (Real.log_natCast_nonneg M) (by positivity)
  have hnorm := norm_sub_le (GoldbachTransitionSquare.fourierSum M ArithmeticFunction.vonMangoldt t)
    (GoldbachTransitionSquare.fourierSum M ArithmeticFunction.vonMangoldt t-
      GoldbachTransitionSquare.fourierSum M primeLog t)
  rw [sub_sub_cancel,hprime] at hnorm
  rw [hprime] at hres
  nlinarith only [hV,hres,hnorm,herr,
    mul_nonneg (pow_nonneg (Real.log_natCast_nonneg M) 4) (Real.rpow_nonneg hx.le (137/160:ℝ))]

theorem arcs_measurable (M : ℕ) : MeasurableSet (arcs M) := by
  have h : arcs M = ⋃ q : ℕ, ⋃ a : ℕ,
      if 1≤q ∧ q≤cutoff M ∧ a≤q ∧ a.Coprime q then
        {t : ℝ | |t-(a:ℝ)/q| ≤ (cutoff M:ℝ)/((q:ℝ)*M)} else ∅ := by
    ext t; simp only [arcs,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q,a,h1,h2,h3,h4,he⟩
      exact ⟨q,a,by rw [ite_eq_left (show 1≤q ∧ q≤cutoff M ∧ a≤q ∧ a.Coprime q from ⟨h1,h2,h3,h4⟩)]; exact he⟩
    · rintro ⟨q,a,h⟩
      split at h
      next hc => exact ⟨q,a,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,h⟩
      next => exact False.elim h
  rw [h]
  apply MeasurableSet.iUnion; intro q
  apply MeasurableSet.iUnion; intro a
  split <;> first | exact measurableSet_le (by fun_prop) measurable_const | exact MeasurableSet.empty

def coefficientOn (A : Set ℝ) (P Q : Finset ℕ) (L n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, A.indicator (fun u => (1-evenBox L u)*productCoeff P Q n u) t

private theorem coeff_eq (A : Set ℝ) (P Q : Finset ℕ) (L n : ℕ) :
    coefficientOn A P Q L n = fourierCoeffOn (zero_lt_one : (0:ℝ)<1)
      (A.indicator (fun t => (1-evenBox L t)*primeSum P t*primeSum Q t)) (n:ℤ) := by
  rw [coefficientOn,fourierCoeffOn_eq_integral,sub_zero,one_div_one,one_smul]
  apply intervalIntegral.integral_congr; intro t _
  simp only [smul_eq_mul,fourier_coe_apply]
  by_cases ht : t∈A
  · simp only [Set.indicator_of_mem ht,productCoeff,wave]
    push_cast
    ring_nf
  · simp [ht]

private theorem energy {M L : ℕ} (hL : 0<L) {A : Set ℝ} (hA : MeasurableSet A)
    (Q : Finset ℕ) (U : ℝ)
    (hsup : ∀ t∈Set.Icc (0:ℝ) 1, t∈A → ‖primeSum (Icc 0 M) t‖≤U) (J : Finset ℕ) :
    (∑ n ∈ J, ‖coefficientOn A (Icc 0 M) Q L n‖^2) ≤
      (2*U)^2 * ∑ q ∈ Q, (primeLog q)^2 := by
  let P := Icc 0 M
  let F := fun t => (1-evenBox L t)*primeSum P t*primeSum Q t
  have hc : Continuous F := by unfold F evenBox primeSum wave; fun_prop
  have hm : MemLp (A.indicator F) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    apply MemLp.indicator hA.nullMeasurableSet
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).intervalIntegrable (μ:=volume) 0 1).1
  have hp := hasSum_sq_fourierCoeffOn zero_lt_one hm
  have hJ := sum_le_hasSum (J.image (fun n : ℕ => (n:ℤ))) (fun n _ => sq_nonneg ‖fourierCoeffOn zero_lt_one (A.indicator F) n‖) hp
  simp only [sub_zero,inv_one,one_smul] at hJ
  rw [sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp h)] at hJ
  simp_rw [coeff_eq]
  apply hJ.trans
  have hpt (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖A.indicator F t‖^2≤(2*U)^2*‖primeSum Q t‖^2 := by
    by_cases htA : t∈A
    · rw [Set.indicator_of_mem htA]
      dsimp only [F]
      rw [norm_mul,norm_mul,mul_pow,mul_pow]
      have hw : ‖1-evenBox L t‖≤2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith only [evenBox_norm hL t])
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hsup t ht htA) 2) (sq_nonneg _) (by positivity)).trans_eq
          (by rw [mul_pow])) (sq_nonneg _)
    · simp only [Set.indicator_of_notMem htA,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
  have hb : Continuous (fun t=>‖primeSum Q t‖^2) := by unfold primeSum wave; fun_prop
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (2*U)^2*‖primeSum Q t‖^2 := by
      apply intervalIntegral.integral_mono_on zero_le_one _ ((hb.intervalIntegrable _ _).const_mul _) hpt
      have he (t : ℝ) : ‖A.indicator F t‖^2 = A.indicator (fun z => ‖F z‖^2) t := by
        by_cases ht : t∈A <;> simp [ht]
      simp_rw [he]
      have hI := (hc.norm.pow 2).intervalIntegrable (μ:=volume) 0 1
      exact ⟨hI.1.indicator hA,hI.2.indicator hA⟩
    _ = _ := by rw [intervalIntegral.integral_const_mul,primeSum_energy]

def Y (x : ℕ) := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
def L (x : ℕ) := ⌈((2*Y x:ℕ):ℝ)^(7/10:ℝ)⌉₊
def M (x : ℕ) := 3*Y x
def P (x : ℕ) := Icc 0 (M x)
def Q (x : ℕ) := Icc (x-2*Y x) x
def exterior (x : ℕ) := (bands x)ᶜ ∩ (arcs (M x))ᶜ
def medium (x : ℕ) := (bands x)ᶜ ∩ arcs (M x)

private theorem scale_bounds {x : ℕ} (hx : 3≤x) :
    1≤Y x ∧ Y x≤2*x ∧ (x:ℝ)^(7/10:ℝ) ≤ (Y x:ℝ) ∧
      (M x:ℝ)≤12*(x:ℝ)^(7/10:ℝ) ∧ Real.log (M x)≤3*Real.log (x:ℝ) := by
  have h1 : 1≤(x:ℝ) := by exact_mod_cast (by omega : 1≤x)
  have h2 : 1≤((2*x:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤2*x)
  have hp := Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤7/10)
  have hy := Nat.le_ceil (((2*x:ℕ):ℝ)^(7/10:ℝ))
  have hy0 : (x:ℝ)^(7/10:ℝ)≤(Y x:ℝ) := (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show x≤2*x by omega)) (by norm_num : (0:ℝ)≤7/10)).trans hy
  have hNY : 1≤Y x := by exact_mod_cast hp.trans hy0
  have hs : Y x≤2*x := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le h2 (by norm_num))
  have hu : (Y x:ℝ) < ((2*x:ℕ):ℝ)^(7/10:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : ((2*x:ℕ):ℝ)^(7/10:ℝ) ≤ 2*(x:ℝ)^(7/10:ℝ) := by
    push_cast; rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hm3 : M x≤x^3 := by
    dsimp [M]; exact (show 3*Y x≤6*x by omega).trans (by nlinarith [Nat.mul_le_mul_left x (show 6≤x*x by nlinarith)])
  refine ⟨hNY,hs,hy0,?_,?_⟩
  · unfold M; push_cast; linarith only [hpow,hu,hp]
  · have hpos : 0<(M x:ℝ) := by exact_mod_cast (show 0<M x by dsimp [M]; omega)
    have hlog := Real.log_le_log hpos (show (M x:ℝ)≤(x:ℝ)^3 by exact_mod_cast hm3)
    rwa [Real.log_pow] at hlog

theorem medium_has_denominator_at_least_three :
    ∀ᶠ x : ℕ in atTop, ∀t∈medium x, ∃ q a : ℕ, 3≤q ∧ q≤cutoff (M x) ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (cutoff (M x):ℝ)/((q:ℝ)*M x) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/800)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop 2,eventually_ge_atTop (3:ℕ)] with x hpower hx
  obtain ⟨hy,_,hyl,_,_⟩ := scale_bounds hx
  have hxp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hm1 : 1≤(M x:ℝ) := by exact_mod_cast (show 1≤M x by dsimp [M]; omega)
  have hmp : 0<(M x:ℝ) := by linarith
  have hlow : (x:ℝ)^(7/10:ℝ)≤M x := hyl.trans (by exact_mod_cast (show Y x≤M x by dsimp [M]; omega))
  have hp := Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤23/80)
  have hceil : (cutoff (M x):ℝ)< (M x:ℝ)^(23/80:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hwidth : (cutoff (M x):ℝ)/(M x) ≤ (x:ℝ)^(-199/400:ℝ) := by
    calc
      _ ≤ (2*(M x:ℝ)^(23/80:ℝ))/(M x) := div_le_div_of_nonneg_right (by linarith only [hp,hceil]) hmp.le
      _ = 2*(M x:ℝ)^(-57/80:ℝ) := by
        rw [mul_div_assoc,show (-57/80:ℝ)=23/80-1 by norm_num,Real.rpow_sub hmp,Real.rpow_one]
      _ ≤ 2*((x:ℝ)^(7/10:ℝ))^(-57/80:ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)) (by norm_num)
      _ ≤ (x:ℝ)^(1/800:ℝ)*((x:ℝ)^(7/10:ℝ))^(-57/80:ℝ) := mul_le_mul_of_nonneg_right hpower (by positivity)
      _ = _ := by rw [←Real.rpow_mul hxp.le,←Real.rpow_add hxp]; norm_num
  intro t ht
  obtain ⟨hout,⟨q,a,hq,hqP,ha,hcop,hap⟩⟩ := ht
  refine ⟨q,a,?_,hqP,ha,hcop,hap⟩
  by_contra! hq3
  apply hout
  have hw : (cutoff (M x):ℝ)/((q:ℝ)*M x) ≤ (x:ℝ)^(-199/400:ℝ) := by
    apply le_trans _ hwidth
    apply div_le_div_of_nonneg_left (by positivity) hmp
    exact le_mul_of_one_le_left hmp.le (by exact_mod_cast hq)
  by_cases hq1 : q=1
  · subst q
    exact Set.mem_iUnion.mpr ⟨(2*(a:ℤ)),by simpa using hap.trans hw⟩
  · have heq : q=2 := by omega
    subst q; exact Set.mem_iUnion.mpr ⟨(a:ℤ),by simpa using hap.trans hw⟩

def largeExterior (x : ℕ) : Finset ℕ := (Icc x (x+x.sqrt)).filter (fun n =>
  (Y x:ℝ)/16 ≤ ‖coefficientOn (exterior x) (P x) (Q x) (L x) n‖)

/-- For the full square-root coefficient window the exterior leaves a strict
power saving, uniformly at every base point x. -/
theorem exterior_power :
    ∀ᶠ x : ℕ in atTop, ((largeExterior x).card:ℝ) ≤ (x:ℝ)^(799/1600:ℝ) := by
  let C : ℝ := 256*4*50000000^2*63
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/10)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp minor_sup
  have hlogs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (GoldbachOC103.eventually_power_log_bound 0 (1/1600) C 1 10 (by norm_num) (by norm_num))
  filter_upwards [hg.eventually_ge_atTop (N:ℝ),hlogs,eventually_ge_atTop (3:ℕ)] with x hn hlog hx
  obtain ⟨hy,hY,hyl,hm,hlogM⟩ := scale_bounds hx
  have hxp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hyp : 0<(Y x:ℝ) := by exact_mod_cast hy
  have hnM : N≤M x := by
    have hNY : N≤Y x := by exact_mod_cast hn.trans hyl
    dsimp [M]; omega
  have hL : 0<L x := by
    unfold L; apply Nat.ceil_pos.mpr; apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0<2*Y x by omega)
  let U := 50000000*(Real.log x)^4*(x:ℝ)^(959/1600:ℝ)
  have hsup (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (he : t∈exterior x) :
      ‖primeSum (Icc 0 (M x)) t‖≤U := by
    have hb := hN (M x) hnM t ht he.2
    have hmx := Real.rpow_le_rpow (Nat.cast_nonneg (M x)) hm (by norm_num : (0:ℝ)≤137/160)
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hxp.le,
      show (7/10:ℝ)*(137/160)=959/1600 by norm_num] at hmx
    have h12 := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤12) (by norm_num : (137/160:ℝ)≤1)
    have hmb := hmx.trans (mul_le_mul_of_nonneg_right h12 (by positivity))
    have hlogpow := pow_le_pow_left₀ (Real.log_natCast_nonneg (M x)) hlogM 4
    apply hb.trans
    calc
      _ ≤ 50000*(3*Real.log (x:ℝ))^4*(12*(x:ℝ)^(959/1600:ℝ)) := by gcongr
      _ ≤ _ := by
        dsimp [U]
        nlinarith only [mul_nonneg (pow_nonneg (Real.log_natCast_nonneg x) 4) (Real.rpow_nonneg hxp.le (959/1600:ℝ))]
  have hA : MeasurableSet (exterior x) := (bands_measurable x).compl.inter (arcs_measurable _).compl
  have he := energy hL hA (Q x) U hsup (largeExterior x)
  have hcount : ((largeExterior x).card:ℝ)*((Y x:ℝ)/16)^2 ≤
      ∑ n ∈ largeExterior x, ‖coefficientOn (exterior x) (P x) (Q x) (L x) n‖^2 := by
    calc
      _ = ∑ _n ∈ largeExterior x, ((Y x:ℝ)/16)^2 := by simp
      _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2 2)
  have hQ : (∑ q ∈ Q x, (primeLog q)^2) ≤ 63*(Y x:ℝ)*(Real.log x)^2 :=
    (le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))).trans (block_energy hx hy hY)
  have hglobal := (hcount.trans he).trans (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))
  have hh := hlog.2
  simp only [Real.rpow_zero,mul_one,one_mul] at hh
  have halg : (2*U)^2*(63*(Y x:ℝ)*(Real.log x)^2) =
      (C*(Real.log x)^10*(x:ℝ)^(1918/1600:ℝ))*((Y x:ℝ)/256) := by
    dsimp [U,C]
    rw [show (1918/1600:ℝ)=(959/1600:ℝ)*(2:ℕ) by norm_num,Real.rpow_mul_natCast hxp.le]
    ring
  have hs : (C*(Real.log x)^10*(x:ℝ)^(1918/1600:ℝ)) ≤ (x:ℝ)^(799/1600:ℝ)*(Y x:ℝ) := by
    calc
      _ ≤ (x:ℝ)^(1/1600:ℝ)*(x:ℝ)^(1918/1600:ℝ) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (x:ℝ)^(799/1600:ℝ)*(x:ℝ)^(7/10:ℝ) := by rw [←Real.rpow_add hxp,←Real.rpow_add hxp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hyl (by positivity)
  apply (mul_le_mul_iff_left₀ (by positivity : 0<((Y x:ℝ)/16)^2)).mp
  apply hglobal.trans
  rw [halg]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0≤(Y x:ℝ)/256)).trans_eq (by ring)

theorem split_residual (x n : ℕ) :
    coefficientOn (bands x)ᶜ (P x) (Q x) (L x) n =
      coefficientOn (medium x) (P x) (Q x) (L x) n +
      coefficientOn (exterior x) (P x) (Q x) (L x) n := by
  let F := fun u => (1-evenBox (L x) u)*productCoeff (P x) (Q x) n u
  have hF : Continuous F := by unfold F evenBox productCoeff primeSum wave; fun_prop
  have hf := hF.intervalIntegrable (μ:=volume) 0 1
  have hi (A : Set ℝ) (hA : MeasurableSet A) : IntervalIntegrable (A.indicator F) volume 0 1 :=
    ⟨hf.1.indicator hA,hf.2.indicator hA⟩
  have hm : MeasurableSet (medium x) := (bands_measurable x).compl.inter (arcs_measurable _)
  have he : MeasurableSet (exterior x) := (bands_measurable x).compl.inter (arcs_measurable _).compl
  change (∫ t in (0:ℝ)..1, (bands x)ᶜ.indicator F t) =
    (∫ t in (0:ℝ)..1, (medium x).indicator F t)+(∫ t in (0:ℝ)..1, (exterior x).indicator F t)
  rw [←intervalIntegral.integral_add (hi _ hm) (hi _ he)]
  apply intervalIntegral.integral_congr; intro t _
  by_cases hb : t∈bands x <;> by_cases ha : t∈arcs (M x) <;> simp [medium,exterior,hb,ha]

/-- Outside a set of size x^(799/1600), every actual even Goldbach miss
forces a negative signed coefficient on arcs of denominator at least 3.
The two prime blocks and all masks stay fixed over the whole window. -/
theorem square_window_medium_reduction :
    ∀ᶠ x : ℕ in atTop,
      ∃ Z ⊆ Icc x (x+x.sqrt), (Z.card:ℝ) ≤ (x:ℝ)^(799/1600:ℝ) ∧
      (∀ t∈medium x, ∃ q a : ℕ, 3≤q ∧ q≤cutoff (M x) ∧ a≤q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ (cutoff (M x):ℝ)/((q:ℝ)*M x)) ∧
      ∀ n∈Icc x (x+x.sqrt), n∉Z → Even n → (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
        (coefficientOn (medium x) (P x) (Q x) (L x) n).re ≤ -(Y x:ℝ)/16 := by
  filter_upwards [exterior_power,medium_has_denominator_at_least_three,actual_miss_away_from_principal] with x hpow hgeom hmiss
  refine ⟨largeExterior x,filter_subset _ _,hpow,hgeom,?_⟩
  intro n hn hout he hnone
  let j := n-x
  have heq : x+j=n := by dsimp [j]; have hh := (mem_Icc.mp hn).1; omega
  have hj : j≤x.sqrt := by dsimp [j]; have hh := (mem_Icc.mp hn).2; omega
  have ht := hmiss j hj (heq ▸ he) (heq ▸ hnone)
  change (coefficientOn (bands x)ᶜ (P x) (Q x) (L x) (x+j)).re ≤ -(Y x:ℝ)/8 at ht
  rw [heq,split_residual,Complex.add_re] at ht
  have hb : ‖coefficientOn (exterior x) (P x) (Q x) (L x) n‖ < (Y x:ℝ)/16 := by
    by_contra! h
    exact hout (mem_filter.mpr ⟨hn,h⟩)
  have hr := (abs_le.mp (Complex.abs_re_le_norm (coefficientOn (exterior x) (P x) (Q x) (L x) n))).1
  linarith only [ht,hb,hr]

end
end GoldbachAsymmetricMedium

/-! Many distinct represented even integers in every short window, with a
single large prime summand working simultaneously for all admissible lengths. -/
namespace GoldbachShortWindowCount
open Finset Filter GoldbachBalancedShortPrimes GoldbachDyadicBridge
open GoldbachOC103 GoldbachPrimeBridge
open scoped BigOperators Classical
noncomputable section
open Classical in
def withSummand (x H q : ℕ) : Finset ℕ :=
  (Ioc x (x+H)).filter (fun n => Even n ∧ ∃ p : ℕ, p.Prime ∧ p+q=n)

theorem fixed_summand (a : ℝ) (ha : (11/16:ℝ)<a) (ha1 : a<1) :
    ∀ᶠ x : ℕ in atTop,
      let Y := ⌈(x:ℝ)^a⌉₊
      let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
      ∃ q ∈ Ioc (x-2*Y) (x-Y), q.Prime ∧ ∀ H : ℕ, L≤H → H≤Y →
        (H:ℝ)/2 ≤ ((withSummand x H q).card:ℝ)*Real.log (3*Y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_floor a ha)
  have ha0 : 0<a := by linarith
  have ht := (tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [nested_window_mass a ha ha1,ht.eventually_ge_atTop (max N 3:ℕ)] with x hw hx
  let Y := ⌈(x:ℝ)^a⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
  change ∃ q ∈ Ioc (x-2*Y) (x-Y), _ at ⊢
  obtain ⟨hL,hLY,h3,_,hmass⟩ := hw
  change 3*Y≤x at h3
  change 0<L at hL
  change (Y:ℝ)*L/4 ≤ nearbyPairMass x Y L at hmass
  have hYN : max N 3≤Y := by exact_mod_cast hx.trans (Nat.le_ceil _)
  have hY3 : 3≤Y := (le_max_right _ _).trans hYN
  have hnon (p : ℕ) : 0≤primeLog p := by simp only [primeLog]; split <;> positivity
  have hpos : 0<nearbyPairMass x Y L := (show 0<(Y:ℝ)*L/4 by positivity).trans_le hmass
  obtain ⟨q,hq,hqpos⟩ := (sum_pos_iff_of_nonneg (fun q _ => mul_nonneg (hnon q)
    (sum_nonneg (fun p _ => hnon p)))).mp hpos
  have hqprime : q.Prime := by by_contra hn; simp [primeLog,hn] at hqpos
  refine ⟨q,hq,hqprime,?_⟩
  intro H hHL hHY
  obtain ⟨hql,hqr⟩ := mem_Ioc.mp hq
  have hNY := (le_max_left _ _).trans hYN
  have hbase : ((x-q:ℕ):ℝ)≤((2*Y:ℕ):ℝ) := by exact_mod_cast (show x-q≤2*Y by omega)
  have hlen : ((2*Y:ℕ):ℝ)^a ≤ (H:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hHL)
  have hp := hN (x-q) (by omega) H
    ((Real.rpow_le_rpow (by positivity) hbase ha0.le).trans hlen) (by omega)
  let ps := (Ioc (x-q) (x-q+H)).filter Nat.Prime
  have hwt : ∑ p ∈ Ioc (x-q) (x-q+H), primeLog p = ∑ p ∈ ps, Real.log (p:ℝ) := by
    simp [primeLog,ps,Finset.sum_filter]
  rw [hwt] at hp
  have hc : ps.card ≤ (withSummand x H q).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p+q)
    · intro p hp
      obtain ⟨hin, hpp⟩ := mem_filter.mp (show p∈ps from hp)
      obtain ⟨hpl,hpr⟩ := mem_Ioc.mp hin
      change p+q ∈ withSummand x H q
      apply mem_filter.mpr
      exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(hpp.odd_of_ne_two (by omega)).add_odd
        (hqprime.odd_of_ne_two (by omega)),p,hpp,rfl⟩
    · intro p _ p' _ hh; exact Nat.add_right_cancel hh
  calc
    _ ≤ _ := hp
    _ ≤ ∑ _p ∈ ps, Real.log (3*Y:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hin,hpp⟩ := mem_filter.mp (show p∈ps from hp)
      obtain ⟨_,hpr⟩ := mem_Ioc.mp hin
      exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast (show p≤3*Y by omega))
    _ = (ps.card:ℝ)*Real.log (3*Y:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (Real.log_nonneg (by exact_mod_cast (show 1≤3*Y by omega)))

/-- Every sufficiently large square-root window has this many distinct even
numbers furnished by one common prime q and distinct primes p. -/
theorem square_root_count :
    ∀ᶠ x : ℕ in atTop, ∃ q : ℕ, q.Prime ∧
      (x.sqrt:ℝ)/(2*Real.log x) ≤ ((withSummand x x.sqrt q).card:ℝ) := by
  let a : ℝ := 7/10
  have hratio := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_power_log_bound (a*a) (1/2) 5 1 0 (by norm_num [a]) (by norm_num))
  filter_upwards [fixed_summand a (by norm_num [a]) (by norm_num [a]),
    nested_window_mass a (by norm_num [a]) (by norm_num [a]),hratio,eventually_ge_atTop (2:ℕ)] with x hq hw hr hx
  let Y := ⌈(x:ℝ)^a⌉₊
  let L := ⌈((2*Y:ℕ):ℝ)^a⌉₊
  obtain ⟨q,_,hp,hq⟩ := hq
  obtain ⟨_,_,h3,hupper,_⟩ := hw
  have hL : (L:ℝ) ≤ 5*(x:ℝ)^(a*a) := hupper.trans (mul_le_mul_of_nonneg_right
    (by have ht := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) (by norm_num [a] : a≤1); linarith)
    (by positivity))
  have hs := hr.2
  simp only [pow_zero,mul_one,one_mul] at hs
  have hlow : L ≤ x.sqrt := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    apply Nat.le_floor
    rw [Real.sqrt_eq_rpow]
    exact hL.trans hs
  have hx1 : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  have hhi : x.sqrt ≤ Y := by
    have hh : (x.sqrt:ℝ)≤Real.sqrt (x:ℝ) := Real.nat_sqrt_le_real_sqrt
    rw [Real.sqrt_eq_rpow] at hh
    exact_mod_cast hh.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [a] : 1/2≤a)).trans (Nat.le_ceil _))
  have hb := hq x.sqrt hlow hhi
  have hYpos : 0<Y := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<x by omega)) _)
  have hlog : Real.log (3*Y:ℝ) ≤ Real.log x := Real.log_le_log (by positivity) (by exact_mod_cast h3)
  have hlogpos := Real.log_pos (by exact_mod_cast (show 1<x by omega) : (1:ℝ)<x)
  refine ⟨q,hp,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hb.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))]

end
end GoldbachShortWindowCount

open Finset Filter MeasureTheory GoldbachDyadicBridge GoldbachAsymmetricBox GoldbachAsymmetricMedium
open scoped BigOperators Topology Classical
noncomputable section
/-- An unconditional certificate for the first premise. All prime polynomials
and the Fourier mask are fixed over each square-root window. -/
theorem Conjectures.Cuts.Taskc715f1d3f5ffd361790664f0 : (∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       (↑{x4 ∈ Finset.Icc x2 (x2 + x2.sqrt) |                 (fun (x5 : ℕ) => (4 : ℕ) ≤ x5 ∧ Even x5 ∧ ∀ x6 ∈ Finset.range (x5 + (1 : ℕ)), ¬(Nat.Prime x6 ∧ Nat.Prime (x5 - x6))) x4 ∧                   ¬(fun (x5 x6 : ℕ) =>                         have x7 : ℕ := ⌈(↑((2 : ℕ) * x5) : ℝ) ^ (7 / 10 : ℝ)⌉₊;                         have x8 : ℕ := ⌈(↑((2 : ℕ) * x7) : ℝ) ^ (7 / 10 : ℝ)⌉₊;                         have x9 : ℕ := (3 : ℕ) * x7;                         have x10 : ℕ := ⌈(↑x9 : ℝ) ^ (23 / 80 : ℝ)⌉₊;                         have x11 : ℤ → ℝ → ℂ := fun (x11 : ℤ) (x12 : ℝ) => Complex.exp (Complex.I * (↑((2 : ℝ) * Real.pi * (↑x11 : ℝ) * x12) : ℂ));                         have x12 : Finset ℕ → ℝ → ℂ := fun (x12 : Finset ℕ) (x13 : ℝ) => ∑ x14 ∈ x12, (↑(if Nat.Prime x14 then Real.log (↑x14 : ℝ) else (0 : ℝ)) : ℂ) * x11 (↑x14 : ℤ) x13;                         have x13 : ℝ → ℂ := fun (x13 : ℝ) => (↑x8 : ℂ)⁻¹ * ∑ x14 ∈ Finset.range x8, x11 (-((2 : ℤ) * (↑(x14 + (1 : ℕ)) : ℤ))) x13;                         have x14 : ℝ → ℂ := fun (x14 : ℝ) => x12 (Finset.Icc (0 : ℕ) x9) x14 * x12 (Finset.Icc (x5 - (2 : ℕ) * x7) x5) x14 * x11 (-(↑x6 : ℤ)) x14;                         have x15 : Set ℝ := (⋃ (x15 : ℤ), {x16 : ℝ | |x16 - (↑x15 : ℝ) / (2 : ℝ)| ≤ (↑x5 : ℝ) ^ (-199 / 400 : ℝ)})ᶜ ∩ {x15 : ℝ | ∃ (x16 : ℕ) (x17 : ℕ), (1 : ℕ) ≤ x16 ∧ x16 ≤ x10 ∧ x17 ≤ x16 ∧ x17.Coprime x16 ∧ |x15 - (↑x17 : ℝ) / (↑x16 : ℝ)| ≤ (↑x10 : ℝ) / ((↑x16 : ℝ) * (↑x9 : ℝ))};                         (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x13 x16 * x14 x16).re + (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (fun (x17 : ℝ) => ((1 : ℂ) - x13 x17) * x14 x17) x16).re ≤ (3 : ℝ) * (↑x7 : ℝ) / (16 : ℝ))                       x2 x4}.card :           ℝ) ≤         (↑x2 : ℝ) ^ (799 / 1600 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [exterior_power,principal_residual_small] with x hExt hSmall
  apply le_trans _ hExt
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hin,hmiss,hscore⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  refine ⟨hin,?_⟩
  by_contra! hext
  apply hscore
  let F := productCoeff (P x) (Q x) n
  let G := fun u => (1-evenBox (L x) u)*F u
  have hF : Continuous F := by unfold F productCoeff primeSum wave; fun_prop
  have hK : Continuous (evenBox (L x)) := by unfold evenBox wave; fun_prop
  have hcG : Continuous G := (continuous_const.sub hK).mul hF
  have hf := hcG.intervalIntegrable (μ:=volume) 0 1
  have hm := bands_measurable x
  have hiA : IntervalIntegrable ((bands x).indicator G) volume 0 1 := ⟨hf.1.indicator hm,hf.2.indicator hm⟩
  have hiB : IntervalIntegrable ((bands x)ᶜ.indicator G) volume 0 1 := ⟨hf.1.indicator hm.compl,hf.2.indicator hm.compl⟩
  have hall : (∫ t in (0:ℝ)..1,F t) =
      (∫ t in (0:ℝ)..1,evenBox (L x) t * F t) + coefficientOn (bands x) (P x) (Q x) (L x) n +
      coefficientOn (bands x)ᶜ (P x) (Q x) (L x) n := by
    rw [add_assoc]
    change _ = _ + ((∫ t in (0:ℝ)..1, (bands x).indicator G t)+(∫ t in (0:ℝ)..1, (bands x)ᶜ.indicator G t))
    rw [←intervalIntegral.integral_add hiA hiB]
    rw [←intervalIntegral.integral_add (f:=fun t => evenBox (L x) t*F t)
      (g:=fun t => (bands x).indicator G t+(bands x)ᶜ.indicator G t)
      ((hK.mul hF).intervalIntegrable _ _) (hiA.add hiB)]
    apply intervalIntegral.integral_congr; intro t _
    by_cases ht : t∈bands x <;> simp [G,ht] <;> ring
  have hz : mass (P x) (Q x) n=0 := by
    unfold mass
    apply sum_eq_zero; intro q hq
    apply sum_eq_zero; intro p hp
    by_cases h : p+q=n
    · have hnp : ¬(p.Prime ∧ q.Prime) := by
        intro hpq
        exact hmiss.2.2 p (mem_range.mpr (by omega)) ⟨hpq.1, by simpa [show n-p=q by omega] using hpq.2⟩
      by_cases hpp : p.Prime
      · have hqq : ¬q.Prime := fun e => hnp ⟨hpp,e⟩
        simp [h,primeLog,hqq]
      · simp [h,primeLog,hpp]
    · simp [h]
  rw [show (∫ t in (0:ℝ)..1,F t) = (mass (P x) (Q x) n:ℂ) from actual_coefficient ..,
    hz,Complex.ofReal_zero,split_residual] at hall
  have hr := congrArg Complex.re hall
  simp only [Complex.zero_re,Complex.add_re] at hr
  have hband := (abs_le.mp (Complex.abs_re_le_norm (coefficientOn (bands x) (P x) (Q x) (L x) n))).1
  have hout := (abs_le.mp (Complex.abs_re_le_norm (coefficientOn (exterior x) (P x) (Q x) (L x) n))).1
  have hs := hSmall n
  change ‖coefficientOn (bands x) (P x) (Q x) (L x) n‖ ≤ (Y x:ℝ)/8 at hs
  change ‖coefficientOn (exterior x) (P x) (Q x) (L x) n‖ < (Y x:ℝ)/16 at hext
  change (∫ t in (0:ℝ)..1,evenBox (L x) t * F t).re +
    (coefficientOn (medium x) (P x) (Q x) (L x) n).re ≤ 3*(Y x:ℝ)/16
  linarith only [hr,hband,hout,hs,hext]


end
