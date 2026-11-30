import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

/- This module uses the Dirichlet-kernel tail proof and arc split from the project's
BulkSignedExceptionDensity module, with its original attributions below (Apache-2.0).
The denominator cutoff and geometric scale are separated from the spectral length. -/
namespace GoldbachSmallMajor
open Finset Filter MeasureTheory Real
open scoped Topology ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
noncomputable section
/-! The Dirichlet kernel tail estimate adapts the proof in goldbach-proofs PR #3708,
which builds on the kernel estimate in PR #3678 (Apache-2.0). -/

private theorem continuous_kernel (M : ℕ) : Continuous (kernel M) := by
  unfold kernel phase
  fun_prop

private theorem norm_kernel_neg (n : ℕ) (t : ℝ) : ‖kernel n (-t)‖ = ‖kernel n t‖ := by
  have h (x : ℝ) : phase (-x) = conj (phase x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hh : kernel n (-t) = conj (kernel n t) := by
    unfold kernel
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_neg, h])
  rw [hh, Complex.norm_conj]

private theorem norm_kernel_le_inv_of_chord (n : ℕ) {α t : ℝ}
    (hα : 0 < α * t) (hs : α * t ≤ Real.sin (Real.pi * t)) :
    ‖kernel n t‖ ≤ 1 / (α * t) := by
  let z := phase t
  have hnorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have hp (k : ℕ) : phase ((k : ℝ) * t) = z ^ k := by
    dsimp [z, phase]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgeom : kernel n t * (z - 1) = z ^ (n+1) - 1 := by
    unfold kernel
    simp_rw [hp]
    exact geom_sum_mul z (n+1)
  have hz' : ‖z - 1‖ = ‖2 * Real.sin (Real.pi * t)‖ := by
    dsimp [z, phase]
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    congr 3
    ring
  have hz : 2 * (α * t) ≤ ‖z - 1‖ := by
    rw [hz', Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hprod : ‖kernel n t‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc
      _ ≤ ‖z ^ (n+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [hnorm, one_add_one_eq_two]
  have h := (mul_le_mul_of_nonneg_left hz (norm_nonneg (kernel n t))).trans hprod
  apply (le_div_iff₀ hα).mpr
  have h' : 2 * (‖kernel n t‖ * (α * t)) ≤ 2 := by
    convert h using 1
    ring
  linarith

private theorem norm_kernel_le_inv (n : ℕ) {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1/2) :
    ‖kernel n t‖ ≤ 1 / (2 * t) := by
  apply norm_kernel_le_inv_of_chord n (by positivity)
  have hh := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht.le)
    (show Real.pi * t ≤ Real.pi / 2 by nlinarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le])
  calc
    2 * t = 2 / Real.pi * (Real.pi * t) := by field_simp
    _ ≤ _ := hh

private theorem kernel_tail (n : ℕ) {b : ℝ} (hb : 0 < b) (hhalf : b ≤ 1/2) :
    (∫ t in b..(1/2 : ℝ), ‖kernel n t‖^2) ≤ 1/(4*b) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc b (1/2) := by
    rw [Set.uIcc_of_le hhalf]
    exact fun h => (not_le_of_gt hb) h.1
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) MeasureTheory.volume b (1/2) :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr hzero)
  have hmono :
      (∫ t in b..(1/2 : ℝ), ‖kernel n t‖^2) ≤ ∫ t in b..(1/2 : ℝ), (1/4 : ℝ) * t^(-2 : ℤ) := by
    apply intervalIntegral.integral_mono_on hhalf ((continuous_kernel n).norm.pow 2 |>.intervalIntegrable _ _)
      (hint.const_mul _)
    intro t ht
    have ht0 := hb.trans_le ht.1
    calc
      _ ≤ (1/(2*t))^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_kernel_le_inv n ht0 ht.2) 2
      _ = _ := by rw [zpow_neg]; field_simp; norm_num
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    integral_zpow (n := -2) (Or.inr ⟨by decide, hzero⟩)]
  norm_num [zpow_neg]
  have hh : 0 < b⁻¹ := inv_pos.mpr hb
  ring_nf
  linarith

private theorem continuous_twisted (M n : ℕ) :
    Continuous (GoldbachEstermannKernel.twisted M n) := by
  unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
  fun_prop

private theorem norm_twisted (M n : ℕ) (t : ℝ) :
    ‖GoldbachEstermannKernel.twisted M n t‖ = ‖kernel M t‖^2 := by
  change ‖kernel M t ^ 2 * phase (-(n:ℝ)*t)‖ = _
  rw [norm_mul, norm_pow, show ‖phase (-(n:ℝ)*t)‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _, mul_one]

/-- The part of the full-period coefficient discarded outside a symmetric arc
has norm at most the two Dirichlet kernel tails. -/
theorem truncate_coefficient (M n : ℕ) (hn : n ≤ M) {b : ℝ}
    (hb : 0 < b) (hhalf : b ≤ 1/2) :
    ‖(∫ t in -b..b, GoldbachEstermannKernel.twisted M n t) - ((n:ℂ)+1)‖ ≤ 1/(2*b) := by
  let f := GoldbachEstermannKernel.twisted M n
  have hint (x y : ℝ) : IntervalIntegrable f volume x y :=
    (continuous_twisted M n).intervalIntegrable x y
  have hneg : (∫ t in (-(1/2) : ℝ)..-b, ‖kernel M t‖^2) =
      ∫ t in b..(1/2 : ℝ), ‖kernel M t‖^2 := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => ‖kernel M t‖^2) (a := b) (b := (1/2 : ℝ))
    rw [← h]
    exact intervalIntegral.integral_congr (fun t _ => by rw [norm_kernel_neg])
  have hl : ‖∫ t in (-(1/2) : ℝ)..-b, f t‖ ≤ 1/(4*b) := by
    apply (intervalIntegral.norm_integral_le_integral_norm (neg_le_neg hhalf)).trans
    simp only [f, norm_twisted, hneg]
    exact kernel_tail M hb hhalf
  have hr : ‖∫ t in b..(1/2 : ℝ), f t‖ ≤ 1/(4*b) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hhalf).trans
    simp only [f, norm_twisted]
    exact kernel_tail M hb hhalf
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hint (-(1/2)) (-b)) (hint (-b) b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hint (-(1/2)) b) (hint b (1/2))
  have hfull : (∫ t in (-(1/2) : ℝ)..1/2, f t) = (n:ℂ)+1 :=
    GoldbachEstermannKernel.full_coefficient M n hn
  have hsub : (∫ t in -b..b, f t) - ((n:ℂ)+1) =
      - ((∫ t in (-(1/2) : ℝ)..-b, f t) + ∫ t in b..(1/2 : ℝ), f t) := by
    rw [← hfull, ← h₂, ← h₁]
    ring
  change ‖(∫ t in -b..b, f t) - ((n:ℂ)+1)‖ ≤ _
  rw [hsub, norm_neg]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ 1/(4*b) + 1/(4*b) := add_le_add hl hr
    _ = _ := by ring

private theorem phase_add_formula (u v : ℝ) : phase (u+v) = phase u * phase v := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Approximate the major coefficient by the same truncated singular series
for any spectrum length at least the target. -/
theorem approximation {Q N H M n : ℕ} (hsep : 2*Q^2 < N) (hn : n ≤ M)
    (hQH : Q ≤ H) (hwidth : (Q:ℝ)*M ≤ (H:ℝ)*N) (hM : 0<M) :
    ‖GoldbachBlockGeometry.majorContribution Q N (fun t => primeSum M t ^ 2 * phase (-(n:ℝ)*t)) -
      ∑ q ∈ Icc 1 Q, coefficient q n * ((n:ℂ)+1)‖ ≤
    GoldbachMajorArc.Polylog.totalArcError H M (n:ℝ) +
      ∑ q ∈ Icc 1 Q, ‖coefficient q n‖ * ((q:ℝ)*N/(2*Q)) := by
  let F (t : ℝ) := primeSum M t ^ 2 * phase (-(n:ℝ)*t)
  let C (q a : ℕ) := unitMean q a ^ 2 * phase (-(n:ℝ)*GoldbachBlockGeometry.center q a)
  let K := GoldbachEstermannKernel.twisted M n
  let A := GoldbachBlockGeometry.majorContribution Q N F
  let J (q : ℕ) := ∫ t in -(GoldbachBlockGeometry.width Q N q)..GoldbachBlockGeometry.width Q N q, K t
  let model := ∑ q ∈ Icc 1 Q, coefficient q n * J q
  let full := ∑ q ∈ Icc 1 Q, coefficient q n * ((n:ℂ)+1)
  have hC : C 1 0 = C 1 1 := by
    have hu (a : ℕ) : unitMean 1 a = 1 := by
      rw [unitMean_eq_ram (by simp), ram_one]
      simp
    have hz : phase 0 = 1 := by simp [phase]
    have hint : phase (-(n:ℝ)) = 1 := by
      unfold phase
      convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
      push_cast
      ring
    simp [C,hu,GoldbachBlockGeometry.center,hz,hint]
  have hF : Continuous F := by
    unfold F primeSum phase
    fun_prop
  have hK : Continuous K := continuous_twisted M n
  have hcoef (q : ℕ) : (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coefficient q n :=
    sum_centers_eq_coefficient q n
  have herr (q a : ℕ) (t : ℝ) :
      ‖F (GoldbachBlockGeometry.center q a + t) - C q a * K t‖ =
        GoldbachMajorArc.Polylog.modelError M q a (n:ℝ) t := by
    have hprod : C q a * K t = (unitMean q a * kernel M t)^2 *
        phase (-(n:ℝ)*(GoldbachBlockGeometry.center q a+t)) := by
      change (unitMean q a ^ 2 * phase (-(n:ℝ)*GoldbachBlockGeometry.center q a)) *
        (kernel M t ^ 2 * phase (-(n:ℝ)*t)) = _
      rw [show -(n:ℝ)*(GoldbachBlockGeometry.center q a+t) =
        -(n:ℝ)*GoldbachBlockGeometry.center q a + -(n:ℝ)*t by ring,
        phase_add_formula]
      ring
    rw [hprod]
    rfl
  have hA : ‖A - model‖ ≤ GoldbachMajorArc.Polylog.totalArcError H M (n:ℝ) := by
    have h := GoldbachBlockGeometry.major_error F K hF hK C hC hsep
    simp_rw [hcoef, herr] at h
    apply h.trans
    let piece (q a : ℕ) := ∫ t in -(Polylog.width H M q)..Polylog.width H M q,
      Polylog.modelError M q a n t
    apply le_trans (b:=∑ q ∈ Icc 1 Q, ∑ a ∈ range (q+1), piece q a)
    · refine sum_le_sum (fun q hq => sum_le_sum (fun a _ => ?_))
      dsimp only [piece]
      have hN : 0 < N := by omega
      have hqr : 0<(q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
      have hNr : 0<(N:ℝ) := by exact_mod_cast hN
      have hMr : 0<(M:ℝ) := by exact_mod_cast hM
      have hw : GoldbachBlockGeometry.width Q N q ≤ Polylog.width H M q := by
        unfold GoldbachBlockGeometry.width Polylog.width
        apply (div_le_div_iff₀ (mul_pos hqr hNr) (mul_pos hqr hMr)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hwidth hqr.le]
      have hp := GoldbachBlockGeometry.width_nonneg (Q:=Q) N q
      have hcont : Continuous (Polylog.modelError M q a n) := by
        unfold Polylog.modelError primeSum kernel phase
        fun_prop
      exact intervalIntegral.integral_mono_interval (neg_le_neg hw) (by linarith) hw
        (Eventually.of_forall (fun _ => norm_nonneg _)) (hcont.intervalIntegrable _ _)
    · change _ ≤ ∑ q ∈ Icc 1 H, ∑ a ∈ range (q+1), piece q a
      apply sum_le_sum_of_subset_of_nonneg (fun q hq => mem_Icc.mpr
          ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hQH⟩)
      intro q _ _
      apply sum_nonneg
      intro a _
      apply intervalIntegral.integral_nonneg _ (fun _ _ => norm_nonneg _)
      have hw : 0 ≤ Polylog.width H M q := by unfold Polylog.width; positivity
      linarith
  have hsum : ‖model - full‖ ≤
      ∑ q ∈ Icc 1 Q, ‖coefficient q n‖ * ((q:ℝ)*N/(2*Q)) := by
    unfold model full
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    rw [← mul_sub, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    have hQp : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    have hqp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
    have hqr : (1:ℝ)≤q := by exact_mod_cast hq1
    have hMp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hb : 0<GoldbachBlockGeometry.width Q N q := by
      unfold GoldbachBlockGeometry.width
      positivity
    have hhalf : GoldbachBlockGeometry.width Q N q ≤ 1/2 := by
      have hQ : 2*Q ≤ N := by nlinarith only [hsep, Nat.le_self_pow (by decide : 2 ≠ 0) Q]
      have hQr : (2:ℝ)*Q≤N := by exact_mod_cast hQ
      unfold GoldbachBlockGeometry.width
      apply (div_le_iff₀ (mul_pos hqp hMp)).mpr
      nlinarith only [hQr, mul_le_mul_of_nonneg_right hqr hMp.le]
    have ht := truncate_coefficient M n hn hb hhalf
    change ‖J q - ((n:ℂ)+1)‖ ≤ _ at ht
    convert ht using 1
    unfold GoldbachBlockGeometry.width
    field_simp
  change ‖A-full‖ ≤ _
  rw [show A-full = (A-model)+(model-full) by ring]
  exact (norm_add_le _ _).trans (add_le_add hA hsum)

theorem coefficient_partial_floor {Q m : ℕ} (hQ : 1≤Q) (he : Even m) :
    (1:ℝ)/3 ≤ ∑ q ∈ Icc 1 Q, (coefficient q m).re := by
  let W (q : ℕ) : ℝ := if q ≤ Q then 1 else 0
  have h := arithmetic_floor (Q:=Q) he W (fun q => by dsimp [W]; split <;> norm_num)
    (fun i j _ hij => by dsimp [W]; split_ifs <;> norm_num; omega)
    (fun q hq => by simp [W,not_le.mpr hq])
  rw [show W 1=1 by simp [W,hQ]] at h
  apply h.trans_eq
  exact sum_congr rfl fun q hq => by simp [W,(mem_Icc.mp hq).2]

theorem tail_sum_bound {Q N m : ℕ} (hQ : 1≤Q) :
    (∑ q ∈ Icc 1 Q, ‖coefficient q m‖ * ((q:ℝ)*N/(2*Q))) ≤ 2*(Q:ℝ)*N := by
  have hQr : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have ht : ∀ q ∈ Icc 1 Q, ((q:ℝ)*N/(2*Q)) ≤ N/2 := by
    intro q hq
    have hu : (q:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Q)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) N)]
  have hs := sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (ht q hq) (norm_nonneg (coefficient q m)))
  rw [←sum_mul] at hs
  have hsq : Real.sqrt (Q:ℝ) ≤ Q := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr hQr) (Nat.cast_nonneg (α:=ℝ) Q)]⟩
  have hu := (sum_norm_coefficient_le_sqrt Q m).trans (mul_le_mul_of_nonneg_left
    hsq (by norm_num : (0:ℝ)≤4))
  nlinarith [hs,mul_le_mul_of_nonneg_right hu (by positivity : 0≤(N:ℝ)/2)]

theorem finite_floor {Q N H S m : ℕ} (hgeom : 2*Q^2<N) (hm : m≤S) (he : Even m)
    (hQ : 1≤Q) (hQH : Q≤H) (hwidth : (Q:ℝ)*S ≤ (H:ℝ)*N) (hS : 0<S) :
    ((m:ℝ)+1)/3 - Polylog.totalArcError H S m - 2*(Q:ℝ)*N ≤
      (GoldbachBlockGeometry.majorContribution Q N
        (fun t => primeSum S t ^ 2 * phase (-(m:ℝ)*t))).re := by
  have h := approximation hgeom hm hQH hwidth hS
  have ht := tail_sum_bound (m:=m) (N:=N) hQ
  set A := GoldbachBlockGeometry.majorContribution Q N
    (fun t => primeSum S t ^ 2 * phase (-(m:ℝ)*t))
  have hfull : (∑ q ∈ Icc 1 Q, coefficient q m * ((m:ℂ)+1)).re =
      (∑ q ∈ Icc 1 Q, (coefficient q m).re)*((m:ℝ)+1) := by
    rw [←sum_mul,Complex.mul_re,Complex.re_sum]
    simp
  have habs := Complex.re_le_norm ((∑ q ∈ Icc 1 Q, coefficient q m * ((m:ℂ)+1))-A)
  rw [norm_sub_rev,Complex.sub_re,hfull] at habs
  have hf := mul_le_mul_of_nonneg_right (coefficient_partial_floor hQ he)
    (by positivity : (0:ℝ)≤(m:ℝ)+1)
  linarith only [habs,h,ht,hf]

end
end GoldbachSmallMajor

namespace GoldbachSmallMajor
open Finset Filter MeasureTheory Real
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

theorem log_geometry (B : ℕ) (hB : 0<B) :
    ∀ᶠ S : ℕ in atTop, let Q := Polylog.cutoff B S; 48≤Q ∧ 4*Q^4≤S := by
  filter_upwards [BulkCircle.eventually_grid B,eventually_ge_atTop (2^48:ℕ)] with S hgrid hS
  let l := Nat.log 2 (S+2)
  have hl : 48≤l := Nat.le_log_of_pow_le (by decide) (by omega)
  have hQ : l^B≤l^(B+18) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact hl.trans (Nat.le_self_pow hB.ne' l)
  · change 4*(l^B)^4≤S
    change 1000000000*(l^(B+18))^4 ≤ S at hgrid
    exact (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ 4)).trans hgrid

theorem nat_geometry (S Q : ℕ) (hQ : 48≤Q) (hS : 4*Q^4≤S) :
    let N := S/Q^2
    2*Q^2<N ∧ Q*S≤Q^4*N ∧ 48*(Q*N)≤S := by
  let N := S/Q^2
  have hp : 0<Q^2 := by positivity
  have hN : 4*Q^2 ≤ N := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith only [hS])
  have hNpos : 0<N := by omega
  have hN₂ : N+1 ≤ Q*N := by nlinarith only [Nat.mul_le_mul_right N (show 2≤Q by omega),hNpos]
  have hfloor : S < (N+1)*Q^2 := by
    have hmod := Nat.mod_lt S hp
    have hsum := Nat.div_add_mod S (Q^2)
    change S < (S/Q^2+1)*Q^2
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (S/Q^2)]
    omega
  have hupper : S ≤ Q^3*N := by
    calc
      _ ≤ (N+1)*Q^2 := hfloor.le
      _ ≤ Q*N*Q^2 := Nat.mul_le_mul_right _ hN₂
      _ = _ := by ring
  refine ⟨by omega,?_,?_⟩
  · calc
      _ ≤ Q*(Q^3*N) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring
  · calc
      _ ≤ Q*(Q*N) := Nat.mul_le_mul_right _ hQ
      _ = N*Q^2 := by ring
      _ ≤ S := Nat.div_mul_le_self .. 

/-- The same spectrum, set of arcs and constant work for every even frequency in the dyadic
half window. The radii are Q/(q floor(S/Q²)), asymptotic to Q³/(q S). -/
theorem uniform_dilated_small_major (B : ℕ) (hB : 0<B) :
    ∀ᶠ S : ℕ in atTop, let Q := Polylog.cutoff B S
      ∀ m ∈ Finset.Ioc (S/2) S, Even m →
        (S:ℝ)/12 ≤ (GoldbachBlockGeometry.majorContribution Q (S/Q^2)
          (fun t => primeSum S t ^ 2 * phase (-(m:ℝ)*t))).re := by
  filter_upwards [log_geometry B hB,Polylog.eventually_totalArcError_lt (B*4) 0
    (by omega) (show (0:ℝ)<1/24 by norm_num),eventually_gt_atTop 0] with S hg hsw hS
  let Q := Polylog.cutoff B S
  let N := S/Q^2
  obtain ⟨hq,hs⟩ := hg
  obtain ⟨hgeom,hwidth,hloss⟩ := nat_geometry S Q hq hs
  dsimp only
  intro m hm he
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Ioc.mp hm
  have hh : Polylog.cutoff (B*4) S = Q^4 := by simp [Q,Polylog.cutoff,pow_mul]
  have heps := hsw (m:ℝ)
  simp only [pow_zero,one_mul,hh] at heps
  have hhalf : (S:ℝ)≤2*m := by exact_mod_cast (by omega : S≤2*m)
  have hut : 48*((Q:ℝ)*N)≤S := by exact_mod_cast hloss
  have h := finite_floor (m:=m) hgeom hm₂ he (by omega : 1≤Q)
    (Nat.le_self_pow (by decide : 4≠0) Q) (by exact_mod_cast hwidth) hS
  linarith only [h,heps,hhalf,hut]

end GoldbachSmallMajor

theorem Conjectures.Cuts.Taskc81308c0202ae5995782c5dc : (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 < x3 then if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ) else (0 : ℝ); have x3 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x3 x4 x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x2 x4 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑x5 / (↑x7 * ↑x4)}; have x5 : ℕ → ℕ → ℕ := fun (x5 x6 : ℕ) => Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ x5; have x6 : ℕ → ℕ → Set ℝ := fun (x6 x7 : ℕ) => x4 (x7 / x5 x6 x7 ^ (2 : ℕ)) (x5 x6 x7); have x7 : Set ℝ → ℕ → ℕ → ℂ := fun (x7 : Set ℝ) (x8 x9 : ℕ) => intervalIntegral (x7.indicator (x3 x8 (0 : ℕ) x9)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ᶠ (x10 : ℕ) in Filter.atTop, ∀ x11 ∈ Finset.Ioc (x10 / (2 : ℕ)) x10, Even x11 → ↑x10 / (12 : ℝ) ≤ (x7 (x6 x8 x10) x10 x11).re
) := by
  classical
  dsimp only
  intro B hB
  filter_upwards [GoldbachSmallMajor.uniform_dilated_small_major B hB] with S hs m hm he
  have hw (k : ℕ) : (if 0<k then (if k.Prime then Real.log (k:ℝ) else 0) else 0) =
      Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k := by
    cases k with
    | zero => simp [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight]
    | succ k => simp [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight]
  simp only [hw]
  exact hs m hm he
