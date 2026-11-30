import GBLinnikDyadicCapTail
import GBLinnikDyadicPaddedCell

open Real Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicFinalCharge
open GBLinnikDyadicPaddedCaps GBLinnikDyadicPaddedOverlay GBLinnikDyadicCapTail
open GBLinnikDyadicPaddedCell GBLinnikDyadicActualCover GBLinnikDyadicModelProfile
open GBLinnikTransfer
open GBLinnikMajorAnalyticWindow (l2)
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime primeError prime_error_energy)
open GBLinnikMajorAnalyticCompletedZeros (rightNonvanishing)
open GBLinnikMajorAnalyticCompactFirstCharge (log_bound_pow_two)

def bits (L : ℕ) : ℕ := if L<76 then 35 else 40
theorem bits_width (L : ℕ) : (width0 L:ℝ)=1/(2:ℝ)^(bits L) := by
  unfold width0 bits
  split <;> norm_num

private theorem pp_le (a : Cap) (ha : capCheck a) {N : ℕ} (hN : 4≤N)
    (hhi : N≤a.hi) {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Icc (0:ℝ) 1) :
    l2 (volume.restrict E) (fun x => ‖primeError N x‖) ≤ (a.P:ℝ) := by
  rcases ha with ⟨_,_,_,hn,_,_,hsn,hsn2,_,_,_,_,_,_,hP,hP2,_⟩
  have hN0 : 0<N := by omega
  have hc : Continuous (primeError N) := by
    unfold primeError
    apply continuous_finsetSum
    intro j _
    unfold GBLinnikFourier.wave
    fun_prop
  have hi : IntegrableOn (fun x => ‖primeError N x‖^2) (Icc (0:ℝ) 1) :=
    (hc.norm.pow 2).integrableOn_Icc
  have hE' : (∫ x in E, ‖primeError N x‖^2)≤1.4262*Real.log N*√(N:ℝ) := by
    have hh := setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one] at hh
    exact hh.trans (prime_error_energy hN)
  have hLn : Real.log (N:ℝ)≤(lnN a:ℝ) := by
    have hn' : (a.hi:ℝ)≤2^a.nlog := by exact_mod_cast hn
    have hh := log_bound_pow_two (show (0:ℝ)<N by exact_mod_cast hN0) a.nlog
      ((show (N:ℝ)≤a.hi by exact_mod_cast hhi).trans hn')
    unfold lnN
    push_cast
    exact hh
  have hsn' : √(N:ℝ)≤(a.sn:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hsn, (show (N:ℝ)≤a.hi by exact_mod_cast hhi).trans
      (by exact_mod_cast hsn2)⟩
  have hLog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hBn : (1.4262:ℝ)*Real.log N*√(N:ℝ)≤(pp2 a:ℝ) := by
    unfold pp2
    push_cast
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hLn (by norm_num : (0:ℝ)≤1.4262))
      hsn' (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hLog.trans hLn))
    exact h.trans (by nlinarith [mul_nonneg (hLog.trans hLn) ((Real.sqrt_nonneg _).trans hsn')])
  unfold l2
  apply Real.sqrt_le_iff.mpr
  exact ⟨by exact_mod_cast hP,hE'.trans (hBn.trans (by exact_mod_cast hP2))⟩

/-- The actual omitted-region odd-prime energy is covered by the revised
dyadic cell charge including the small pole cross-term overlay. -/
theorem charge {a : Cap} (ha : a∈rows) {N : ℕ} (hN : 4≤N)
    (hlo : a.lo≤N) (hhi : N≤a.hi) (hGRH : rightNonvanishing)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Icc (0:ℝ) 1)
    (hbad : ∀ x∈E, ∃ k<count a.L, extremeCylinder (bits a.L) (Int.fract ((2:ℝ)^k*x)))
    (haway : ∀ x∈E, (a.delta:ℝ)/N < |x| ∧ (a.delta:ℝ)/N < |x-1/2| ∧
      (a.delta:ℝ)/N < |x-1|) :
    (∫ x in E, ‖oddPrime N x‖^2)/((3/4:ℝ)*N) ≤ (a.result:ℝ)+1/10000 := by
  have hcap := cap_of_mem ha
  have hN0 : 0<N := by omega
  have hc : 0<count a.L := by unfold count; split <;> norm_num
  have hb : 2≤bits a.L := by unfold bits; split <;> norm_num
  obtain ⟨hδ,hR⟩ := result_bound ha
  let R : ℝ := (3/4:ℝ)*N
  let B : ℝ := (3/4:ℝ)*a.lo
  let U : ℝ := (a.A:ℝ)+a.V+a.C+a.P
  let I : ℝ := ∫ x in E, ‖oddPrime N x‖^2
  let H : ℝ := ∫ x in E, (profile N x)^2
  let X : ℝ := U^2/B
  let V : ℝ := T a.delta
  have hzR : 0<R := by unfold R; positivity
  have hzB : 0<B := by unfold B; exact mul_pos (by norm_num) (by exact_mod_cast hcap.1)
  have hBR : B≤R := mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by norm_num)
  have hU : 0≤U := by
    rcases hcap with ⟨_,_,_,_,_,_,_,_,hA,_,hV,_,hC,_,hP,_,_⟩
    unfold U
    exact add_nonneg (add_nonneg (add_nonneg (by exact_mod_cast hA) (by exact_mod_cast hV))
      (by exact_mod_cast hC)) (by exact_mod_cast hP)
  have hI : 0≤I := integral_nonneg (fun _ => sq_nonneg _)
  have hH : 0≤H := integral_nonneg (fun _ => sq_nonneg _)
  have hX0 : 0≤X := by unfold X; positivity
  have hV0 : 0≤V := T_nonneg (by positivity)
  have hCalc := actual_omitted_energy N (count a.L) (bits a.L) hc hb hE hsub hbad
    (profile N) (profile_nonneg _) (profile_memlp N hsub)
    (fun x _ k _ a ha β _ hx => profile_dominates_model N k a ha x β hx)
  have hArc := analytic_cell a hcap hN0 hhi hGRH
  rw [bits_width] at hArc
  have hP := pp_le a hcap hN hhi hE hsub
  have hL2 : √I≤U+√H := by
    have h := hCalc.trans (add_le_add (add_le_add hArc hP) le_rfl)
    exact h
  have hz := profile_energy N hN0 (a.delta:ℝ)
    (by exact_mod_cast (show 16≤a.delta by omega)) hE hsub haway
  have hV : H/R≤V := by
    unfold V T R
    apply (div_le_div_of_nonneg_right hz (by positivity)).trans_eq
    field_simp
  have hXR : U^2/R≤X := div_le_div_of_nonneg_left (by positivity) hzB hBR
  have hXroot : U/√R≤√X := by
    apply (Real.le_sqrt (by positivity) hX0).mpr
    rwa [div_pow,Real.sq_sqrt hzR.le]
  have hVroot : √H/√R≤√V := by
    rw [← Real.sqrt_div hH]
    exact Real.sqrt_le_sqrt hV
  have hFinal : I/R≤(√X+√V)^2 := by
    have hL2' := div_le_div_of_nonneg_right hL2 (Real.sqrt_nonneg R)
    rw [← Real.sqrt_div hI,add_div] at hL2'
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hL2'.trans (add_le_add hXroot hVroot)) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hδR : (32:ℝ)≤a.delta := by exact_mod_cast hδ
  have hVtiny : V≤1/25000^2 := tail_small hδR
  have hVp : V≤(pole a:ℝ) := tail_pole hδ
  have hC : X+(pole a:ℝ)≤(a.result:ℝ) := by
    rcases hcap with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hprice⟩
    have h := (show (price a:ℝ)≤(a.result:ℝ) by exact_mod_cast hprice)
    unfold price at h
    push_cast at h
    exact h
  have hX1 : X≤1 := by
    have hp0 : 0≤(pole a:ℝ) := hV0.trans hVp
    have hR' : (a.result:ℝ)≤1 := by exact_mod_cast hR
    linarith only [hC,hp0,hR']
  exact hFinal.trans ((cross_to_overlay hX0 hV0 hX1 hVtiny).trans
    (add_le_add ((add_le_add le_rfl hVp).trans hC) le_rfl))

#print axioms charge
end GBLinnikDyadicFinalCharge
