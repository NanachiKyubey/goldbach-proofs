import Mathlib.Analysis.Complex.Hadamard
import Conjectures.Cuts.Task96f00c71bc59437e7862ed4e
import Conjectures.Cuts.Taskecd192f971c51a98131e4bec

open Conjectures.Goldbach.ZetaZeroCountExplicitAux

namespace Band2500Aux
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate Topology

theorem zeta_height_gt_four {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : 4 < |ρ.im| := by
  have H := (TernaryGoldbach.Explicit.xiF_eq_zero_iff h0 h1).mpr hz
  exact Stechkin.height_gt_four ⟨ρ, by change TernaryGoldbach.Explicit.xiF ρ / 2 = 0; rw [H, zero_div]⟩

theorem analyticOrderNatAt_zeta_conj {ρ : ℂ} (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  apply Taskecd192f9Impl.SlimBase.ZetaCaseQ1.analyticOrderNatAt_riemannZeta_conj
  rintro rfl
  exact lt_irrefl _ h1

end Band2500Aux

namespace StageTwoBand
-- A horizontal first moment to the right of a vertical line controls the
-- exponential mass. Multiplicities may be arbitrary nonnegative weights.

theorem exp_chord {L η d β : ℝ} (hL : 0 ≤ L) (hd : 0 < d) (hβ : β ≤ 1-η) :
    Real.exp (-L*(1-β)) ≤ Real.exp (-L*(η+d)) +
      (Real.exp (-L*η)/d) * max (β-(1-η-d)) 0 := by
  by_cases hb : β ≤ 1-η-d
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hb)]
  · let r := (β-(1-η-d))/d
    have hr : 0 ≤ r := div_nonneg (by linarith) hd.le
    have hr1 : r ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hrd : r*d = β-(1-η-d) := div_mul_cancel₀ _ hd.ne'
    have hc := convexOn_exp.2 (Set.mem_univ (-L*(η+d))) (Set.mem_univ (-L*η))
      (sub_nonneg.mpr hr1) hr (sub_add_cancel 1 r)
    simp only [smul_eq_mul] at hc
    have harg : (1-r)*(-L*(η+d))+r*(-L*η) = -L*(1-β) := by
      linear_combination L * hrd
    rw [harg] at hc
    rw [max_eq_left (by linarith)]
    calc
      _ ≤ _ := hc
      _ ≤ 1*Real.exp (-L*(η+d)) + r*Real.exp (-L*η) := by
        gcongr
        linarith
      _ = _ := by dsimp [r]; ring

theorem mass_of_horizontal_moment {ι : Type*} (Z : Finset ι) (m β : ι → ℝ)
    {L η d N J : ℝ} (hL : 0 ≤ L) (hd : 0 < d)
    (hm : ∀ z ∈ Z, 0 ≤ m z) (hβ : ∀ z ∈ Z, β z ≤ 1-η)
    (hN : ∑ z ∈ Z, m z ≤ N)
    (hJ : ∑ z ∈ Z, m z * max (β z-(1-η-d)) 0 ≤ J) :
    ∑ z ∈ Z, m z * Real.exp (-L*(1-β z)) ≤
      N*Real.exp (-L*(η+d)) + (Real.exp (-L*η)/d)*J := by
  calc
    _ ≤ ∑ z ∈ Z, m z * (Real.exp (-L*(η+d)) +
        (Real.exp (-L*η)/d) * max (β z-(1-η-d)) 0) := by
      exact Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (exp_chord hL hd (hβ z hz)) (hm z hz)
    _ = (∑ z ∈ Z, m z)*Real.exp (-L*(η+d)) +
        (Real.exp (-L*η)/d)*(∑ z ∈ Z, m z * max (β z-(1-η-d)) 0) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.exp_pos _).le hd.le))

end StageTwoBand

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory Filter
open scoped Interval Topology

noncomputable def detect (w : ℂ) : ℂ := w * (2-w)

theorem left_log (w : ℂ) : Real.log ‖detect w‖ ≤ ‖w-1‖^2 := by
  have he : detect w = 1-(w-1)^2 := by unfold detect; ring
  have hn : ‖detect w‖ ≤ 1+‖w-1‖^2 := by
    rw [he]
    calc _ ≤ ‖(1:ℂ)‖ + ‖(w-1)^2‖ := norm_sub_le _ _
         _ = _ := by rw [norm_one,Complex.norm_pow]
  rcases eq_or_ne (detect w) 0 with h | h
  · simp [h]
  · linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr h)]

noncomputable def entireDetector (M : ℂ → ℂ) (s : ℂ) : ℂ :=
  (zetaF s*M s)*(2*(s-1)-zetaF s*M s)

theorem entireDetector_diff {M : ℂ → ℂ} (hM : Differentiable ℂ M) :
    Differentiable ℂ (entireDetector M) :=
  (differentiable_zetaF.mul hM).mul
    (((differentiable_id.sub_const (1:ℂ)).const_mul 2).sub (differentiable_zetaF.mul hM))

theorem entireDetector_off_one (M : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    entireDetector M s = (s-1)^2 * detect (riemannZeta s*M s) := by
  unfold entireDetector detect
  rw [zetaF_of_ne hs]
  ring

theorem weighted_residue {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z w : ℂ} {R : ℝ}
    (hR : 0 < R) (hc : f c ≠ 0) (hx : z.re < w.re) (hy : z.im < w.im)
    (hbox : [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ ball c (R/2))
    (hbd : NoZerosOnSides f z w) :
    (rectInt (fun s => logDeriv f s * (s-z)) z w).im =
      2*Real.pi * ∑ u ∈ (zerosIn f c R (R/2)).filter
        (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im),
          ((divB f c R u).toNat : ℝ)*(u.re-z.re) := by
  have h := rectInt_logDeriv_mul hf hR hc hx hy hbox hbd isOpen_univ (subset_univ _)
    (differentiable_id.sub_const z).differentiableOn
  change rectInt (fun s => logDeriv f s * (s-z)) z w = _ at h
  rw [h]
  simp [Complex.mul_im, Complex.mul_re, Complex.re_sum]

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory Filter
open scoped Interval Topology

-- A zero at radius a can affect the lifted argument on length at most ell-a.

theorem crossing_length {a ell : ℝ} (ha : 0 < a) (hell : ell ≤ 1.046) :
    2*(ell-a) ≤ Real.log (1.5/a) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 2*a by positivity)
  have he : Real.log (1.5/a) = Real.log 3 - Real.log (2*a) := by
    rw [← Real.log_div (by norm_num) (by positivity)]
    congr 1; ring
  rw [he]
  linarith [Real.log_three_gt_d9]

-- Jensen's formula directly controls the lengths charged to all real-part
-- crossings, with their divisor multiplicities and no uniform-radius loss.

theorem jensen_lengths {c : ℂ} {f : ℂ → ℂ} {ell : ℝ} (hell : ell ≤ 1.046)
    (hf : AnalyticOnNhd ℂ f (closedBall c 1.5)) (hc : f c ≠ 0) :
    (∑ᶠ u, (divB f c 1.5 u : ℝ) * (2*max (ell-‖c-u‖) 0)) ≤
      circleAverage (fun u => Real.log ‖f u‖) c 1.5 - Real.log ‖f c‖ := by
  have hf' : AnalyticOnNhd ℂ f (closedBall c |(1.5:ℝ)|) := by rwa [abs_of_pos (by norm_num : (0:ℝ)<1.5)]
  have hj := hf'.circleAverage_log_norm hc
  rw [abs_of_pos (by norm_num : (0:ℝ)<1.5)] at hj
  rw [hj,add_sub_cancel_right]
  apply finsum_le_finsum
  · exact (divB_finite f c 1.5).subset fun _ _ => by simp_all [divB]
  · exact (divB_finite f c 1.5).subset fun _ _ => by simp_all [divB]
  intro u
  by_cases hu : u ∈ closedBall c 1.5
  · by_cases he : c = u
    · subst u
      simp [divB,MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu,
        (hf c hu).analyticOrderAt_eq_zero.mpr hc]
    · have hd : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hu' : ‖c-u‖ ≤ 1.5 := by simpa [mem_closedBall,dist_eq_norm'] using hu
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u)
      rw [← div_eq_mul_inv]
      rcases le_total (ell-‖c-u‖) 0 with h | h
      · rw [max_eq_right h,mul_zero]
        exact Real.log_nonneg ((one_le_div hd).mpr hu')
      · rw [max_eq_left h]
        exact crossing_length hd hell
  · simp [divB, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hu]

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory Filter
open scoped Interval Topology

-- Integration by parts on one straight side, with the complex line element v.

private theorem edge_parts {G : ℂ → ℂ} {P H : ℝ → ℂ} {a b : ℝ} {z v : ℂ}
    (hp : ∀ t : ℝ, HasDerivAt P v t)
    (hh : ∀ t ∈ [[a,b]], HasDerivAt H (v*G (P t)) t)
    (hi : IntervalIntegrable (fun t => G (P t)) volume a b) :
    v * (∫ t in a..b, G (P t)*(P t-z)) =
      (P b-z)*H b - (P a-z)*H a - v*(∫ t in a..b, H t) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun t => P t-z) (v := H) (u' := fun _ => v) (v' := fun t => v*G (P t))
    (fun t _ => ((hp t).sub_const z).hasDerivWithinAt)
    (fun t ht => (hh t ht).hasDerivWithinAt)
    intervalIntegrable_const (hi.const_mul v)
  rw [← intervalIntegral.integral_const_mul]
  convert h using 2
  · funext t
    ring
  · rw [intervalIntegral.integral_const_mul]

-- Logs are lifted continuously from the right. The three matching corner
-- values cancel. The remaining corner has zero multiplier even with winding.

theorem rectangle_parts {G : ℂ → ℂ} (z w : ℂ) (B U R L : ℝ → ℂ)
    (hi : RectIntegrable G z w)
    (hb : ∀ t ∈ [[z.re,w.re]], HasDerivAt B (G (t+z.im*I)) t)
    (hu : ∀ t ∈ [[z.re,w.re]], HasDerivAt U (G (t+w.im*I)) t)
    (hr : ∀ t ∈ [[z.im,w.im]], HasDerivAt R (I*G (w.re+t*I)) t)
    (hl : ∀ t ∈ [[z.im,w.im]], HasDerivAt L (I*G (z.re+t*I)) t)
    (hbr : B w.re = R z.im) (hur : U w.re = R w.im) (hul : U z.re = L w.im) :
    rectInt (fun s => G s*(s-z)) z w =
      (∫ x in z.re..w.re, U x) - (∫ x in z.re..w.re, B x) +
        I*(∫ y in z.im..w.im, L y) - I*(∫ y in z.im..w.im, R y) := by
  have hH (s t : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)+s*I) 1 t :=
    (hasDerivAt_id t).ofReal_comp.add_const _
  have hV (s t : ℝ) : HasDerivAt (fun x : ℝ => (s:ℂ)+x*I) I t := by
    simpa only [ofReal_one,one_mul,id_eq] using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s:ℂ)
  have b := edge_parts (z := z) (hH z.im) (by simpa only [one_mul] using hb) hi.1
  have u := edge_parts (z := z) (hH w.im) (by simpa only [one_mul] using hu) hi.2.1
  have r := edge_parts (z := z) (hV w.re) hr hi.2.2.1
  have l := edge_parts (z := z) (hV z.re) hl hi.2.2.2
  simp only [one_mul] at b u
  simp only [rectInt,smul_eq_mul]
  rw [b,u,r,l,hbr,hur,hul,Complex.re_add_im,sub_self,zero_mul]
  ring

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Set Metric Filter
open scoped Interval Topology

noncomputable def H (v : ℝ) : ℝ := (harmonic ⌊v⌋₊ : ℝ)

theorem detector_order {M : ℂ → ℂ} (hM : Differentiable ℂ M)
    {c u : ℂ} (hc : entireDetector M c ≠ 0) (hu : u ≠ 1) :
    analyticOrderNatAt riemannZeta u ≤ analyticOrderNatAt (entireDetector M) u := by
  let f := entireDetector M
  have hf := entireDetector_diff hM
  have hfa : AnalyticOnNhd ℂ f univ := fun y _ => hf.analyticAt y
  have hfinite : analyticOrderAt f u ≠ ⊤ :=
    hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c) (mem_univ u)
      (by rw [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc]; simp)
  let g := fun s : ℂ => (s-1)*M s*(2*(s-1)-zetaF s*M s)
  have hg : AnalyticAt ℂ g u := by
    have dg : Differentiable ℂ g := ((differentiable_id.sub_const 1).mul hM).mul
      (((differentiable_id.sub_const (1:ℂ)).const_mul 2).sub (differentiable_zetaF.mul hM))
    exact dg.analyticAt u
  have hz : AnalyticAt ℂ riemannZeta u :=
    (show DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} from
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt).analyticAt (isOpen_ne.mem_nhds hu)
  have he : f =ᶠ[𝓝 u] riemannZeta*g := by
    filter_upwards [isOpen_ne.mem_nhds hu] with s hs
    change (zetaF s*M s)*(2*(s-1)-zetaF s*M s) = riemannZeta s*g s
    dsimp [g]
    rw [zetaF_of_ne hs]
    ring
  have h := (analyticOrderAt_congr he).trans (analyticOrderAt_mul hz hg)
  have hz' : analyticOrderAt riemannZeta u ≠ ⊤ := fun hh => hfinite (by simpa [hh] using h)
  have hg' : analyticOrderAt g u ≠ ⊤ := fun hh => hfinite (by simpa [hh] using h)
  change _ ≤ analyticOrderNatAt f u
  unfold analyticOrderNatAt
  rw [h,ENat.toNat_add hz' hg']
  omega

private theorem divisor_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {u c : ℂ} {r : ℝ} (hu : u ∈ closedBall c r) :
    (divB f c r u).toNat = analyticOrderNatAt f u := by
  have ha : AnalyticOnNhd ℂ f (closedBall c r) := fun z _ => hf.analyticAt z
  rw [divB,MeromorphicOn.AnalyticOnNhd.divisor_apply ha hu]
  unfold analyticOrderNatAt
  cases analyticOrderAt f u <;> simp

-- A good rectangle strictly above the target top includes zeros exactly at T.
-- Its left side may be slightly left of sigma; this only increases the moment.

theorem zeta_moment_contour_at {V left : ℝ} {M : ℂ → ℂ} (hM : Differentiable ℂ M)
    (S : Finset ℂ) (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ V)
    {z w c : ℂ} {r : ℝ} (hr : 0 < r) (hc : entireDetector M c ≠ 0)
    (hx : z.re < w.re) (hy : z.im < w.im) (hz : z.re ≤ left) (hw : 1 ≤ w.re)
    (hb : z.im ≤ 100) (ht : V < w.im)
    (hbox : [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ ball c (r/2))
    (hbd : NoZerosOnSides (entireDetector M) z w) :
    2*Real.pi*(∑ u ∈ S, (analyticOrderNatAt riemannZeta u : ℝ)*max (u.re-left) 0) ≤ (rectInt (fun s => logDeriv (entireDetector M) s*(s-z)) z w).im := by
  classical
  let f := entireDetector M
  let A := S.filter (fun u => left < u.re ∧ analyticOrderNatAt riemannZeta u ≠ 0)
  let B := (zerosIn f c r (r/2)).filter
    (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im)
  have hord (u : ℂ) (hu : u ∈ A) : analyticOrderNatAt riemannZeta u ≤ (divB f c r u).toNat ∧ u ∈ B := by
    obtain ⟨hus,hl,hn⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1,hu2,hu3⟩ := hS u hus
    have hin := And.intro (hz.trans_lt hl) (And.intro (hu1.trans_le hw) (And.intro (hb.trans_lt hu2) (hu3.trans_lt ht)))
    have hball := hbox (a := u) (by
      rw [mem_reProdIm,Set.uIcc_of_le hx.le,Set.uIcc_of_le hy.le]
      exact ⟨⟨hin.1.le,hin.2.1.le⟩,⟨hin.2.2.1.le,hin.2.2.2.le⟩⟩)
    have hcl : u ∈ closedBall c r := ball_subset_closedBall ((ball_subset_ball (by linarith : r/2 ≤ r)) hball)
    have hd := divisor_order (entireDetector_diff hM) hcl
    have hne : u ≠ 1 := by intro h; subst u; norm_num at hu2
    have hm := detector_order hM hc hne
    have horder : analyticOrderNatAt riemannZeta u ≤ (divB f c r u).toNat := hd.symm ▸ hm
    refine ⟨horder,Finset.mem_filter.mpr ⟨?_,hin⟩⟩
    simp only [zerosIn,Finset.mem_filter,Set.Finite.mem_toFinset,Function.mem_support]
    refine ⟨?_,by simpa [Metric.mem_ball,dist_eq_norm] using hball⟩
    intro h
    rw [h] at horder
    exact hn (by simpa using horder)
  have hJ : (∑ u ∈ S, (analyticOrderNatAt riemannZeta u : ℝ)*max (u.re-left) 0) = ∑ u ∈ A, (analyticOrderNatAt riemannZeta u : ℝ)*(u.re-left) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hs : left < u.re
    · by_cases hn : analyticOrderNatAt riemannZeta u = 0 <;> simp [hs,hn,max_eq_left (sub_nonneg.mpr hs.le)]
    · simp [hs,max_eq_right (sub_nonpos.mpr (le_of_not_gt hs))]
  rw [weighted_residue (entireDetector_diff hM) hr hc hx hy hbox hbd,hJ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ u ∈ A, ((divB f c r u).toNat : ℝ)*(u.re-z.re) := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul (Nat.cast_le.mpr (hord u hu).1) (sub_le_sub_left hz _)
        (sub_nonneg.mpr (Finset.mem_filter.mp hu).2.1.le) (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (hord u hu).2)
      fun u hu _ => mul_nonneg (by positivity) (sub_nonneg.mpr (Finset.mem_filter.mp hu).2.1.le)

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Set MeasureTheory Finset Real

private theorem phase_le_count {ell x : ℝ} (hx : x ∈ Icc 0 ell) (C : Finset ℝ)
    (phase : ℝ → ℝ) (hc : ContinuousOn phase (Icc 0 ell))
    (h0 : phase ell ≤ Real.pi/2)
    (hzero : ∀ y ∈ Icc 0 ell, Real.cos (phase y) = 0 → y ∈ C) :
    phase x ≤ Real.pi * (1 + ((C.filter (fun y => x ≤ y)).card : ℝ)) := by
  classical
  let K := C.filter (fun y => x ≤ y)
  by_contra! hbig
  change Real.pi * (1+(K.card:ℝ)) < phase x at hbig
  have ex (i : Fin (K.card+1)) : ∃ y : K, phase y = (i.val:ℝ)*Real.pi+Real.pi/2 := by
    have hi : (i.val:ℝ) ≤ K.card := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hnon : (0:ℝ) ≤ i.val := by positivity
    have hr := mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    have hlo : phase ell ≤ (i.val:ℝ)*Real.pi+Real.pi/2 :=
      by linarith [mul_nonneg hnon Real.pi_pos.le]
    have hhi : (i.val:ℝ)*Real.pi+Real.pi/2 ≤ phase x := by linarith [Real.pi_pos]
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.2 (hc.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hlo,hhi⟩
    have hcos : Real.cos (phase y) = 0 := by
      rw [he,Real.cos_add]; simp
    exact ⟨⟨y,Finset.mem_filter.mpr ⟨hzero y ⟨hx.1.trans hy.1,hy.2⟩ hcos,hy.1⟩⟩,he⟩
  choose g hg using ex
  have inj : Function.Injective g := by
    intro i j he
    have eq := (hg i).symm.trans ((congrArg (fun y : K => phase y) he).trans (hg j))
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (add_right_cancel eq))
  have h := Fintype.card_le_of_injective g inj
  simp at h

-- Coordinate zero is the left end of the horizontal edge. A crossing at y
-- contributes for exactly the subinterval from zero to y.

theorem phase_integral_le {ell : ℝ} (hl : 0 ≤ ell) (C : Finset ℝ)
    (hC : ∀ y ∈ C, y ∈ Icc 0 ell) (phase : ℝ → ℝ)
    (hc : ContinuousOn phase (Icc 0 ell)) (h0 : phase ell ≤ Real.pi/2)
    (hzero : ∀ y ∈ Icc 0 ell, Real.cos (phase y) = 0 → y ∈ C) :
    (∫ x in (0:ℝ)..ell, phase x) ≤ Real.pi*(ell + ∑ y ∈ C, y) := by
  classical
  let b (y : ℝ) := (Iic y).indicator (fun _ : ℝ => (1:ℝ))
  have hb (y : ℝ) : IntervalIntegrable (b y) volume 0 ell := by
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_iff.mp (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 ell)).indicator measurableSet_Iic
  have hI (y : ℝ) (hy : y ∈ C) : (∫ x in (0:ℝ)..ell, b y x) = y := by
    have h := intervalIntegral.integral_indicator (μ := volume) (f := fun _ : ℝ => (1:ℝ)) (hC y hy)
    simpa [b,Set.Iic,intervalIntegral.integral_const] using h
  have hs : IntervalIntegrable (fun x => ∑ y ∈ C, b y x) volume 0 ell := by
    rw [show (fun x => ∑ y ∈ C, b y x) = ∑ y ∈ C, b y from funext (fun x => (Finset.sum_apply ..).symm)]
    exact IntervalIntegrable.sum C (fun y _ => hb y)
  have hs' : IntervalIntegrable (fun x => 1+∑ y ∈ C, b y x) volume 0 ell := intervalIntegrable_const.add hs
  calc
    _ ≤ ∫ x in (0:ℝ)..ell, Real.pi*(1+∑ y ∈ C, b y x) := by
      apply intervalIntegral.integral_mono_on hl (hc.intervalIntegrable_of_Icc hl) (hs'.const_mul _) 
      intro x hx
      have h := phase_le_count hx C phase hc h0 hzero
      rw [Finset.card_filter, Nat.cast_sum] at h
      simpa only [b,Set.indicator_apply,Set.mem_Iic,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hs,
        intervalIntegral.integral_finsetSum (fun y _ => hb y)]
      simp [intervalIntegral.integral_const,Finset.sum_congr rfl hI]

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory MeromorphicOn
open scoped Topology

-- Integrated argument on a single horizontal side. The test function f is
-- the analytic reflection whose real zeros detect crossings of the lift.

theorem horizontal_jensen {c : ℂ} {f : ℂ → ℂ} {ell K : ℝ}
    (hl : 0 ≤ ell) (hu : ell ≤ 1.046)
    (hf : AnalyticOnNhd ℂ f (closedBall c 1.5)) (hc : f c ≠ 0)
    (hK : 1 ≤ K) (hbound : ∀ u ∈ sphere c 1.5, ‖f u‖ ≤ K)
    (phase : ℝ → ℝ) (hcont : ContinuousOn phase (Icc 0 ell))
    (hstart : phase ell ≤ Real.pi/2)
    (hzero : ∀ y ∈ Icc 0 ell, Real.cos (phase y) = 0 → f (c+((y-ell:ℝ):ℂ)) = 0) :
    (∫ x in (0:ℝ)..ell, phase x) ≤
      Real.pi*(ell+(Real.log K-Real.log ‖f c‖)/2) := by
  classical
  let D := divB f c 1.5
  let U := (divB_finite f c 1.5).toFinset
  let p (y : ℝ) : ℂ := c+((y-ell:ℝ):ℂ)
  let C := (U.image fun u => u.re-c.re+ell).filter (fun y => y ∈ Icc 0 ell ∧ f (p y) = 0)
  have distp (y : ℝ) (hy : y ∈ Icc 0 ell) : ‖c-p y‖ = ell-y := by
    have e : c-p y = ((ell-y:ℝ):ℂ) := by dsimp [p]; push_cast; ring
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have dpos (y : ℝ) (hy : y ∈ Icc 0 ell) (hz : f (p y) = 0) : 1 ≤ D (p y) := by
    apply TernaryGoldbach.RSBounds.BacklundPairedJensen.divisor_at_zero_ge_one (by norm_num) hf hc _ hz
    rw [mem_closedBall,dist_eq_norm',distp y hy]
    linarith [hy.1]
  have inside (y : ℝ) (hy : y ∈ Icc 0 ell) (hz : f (p y) = 0) : p y ∈ U := by
    have h := dpos y hy hz
    change p y ∈ (divB_finite f c 1.5).toFinset
    rw [Set.Finite.mem_toFinset,Function.mem_support]
    change D (p y) ≠ 0
    omega
  have ph := phase_integral_le hl C (fun _ h => (Finset.mem_filter.mp h).2.1)
    phase hcont hstart (by
      intro y hy hcos
      have hz := hzero y hy hcos
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p y,inside y hy hz,?_⟩,hy,hz⟩
      simp [p])
  let weight (u : ℂ) := (D u : ℝ)*(2*max (ell-‖c-u‖) 0)
  have hj := jensen_lengths hu hf hc
  change (∑ᶠ u, weight u) ≤ _ at hj
  have hsup : Function.support weight ⊆ (U : Set ℂ) := by
    intro u h
    change weight u ≠ 0 at h
    change u ∈ (divB_finite f c 1.5).toFinset
    rw [Set.Finite.mem_toFinset,Function.mem_support]
    intro he
    exact h (by simp [weight,D,he])
  rw [finsum_eq_sum_of_support_subset _ hsup] at hj
  have hinj : Function.Injective p := by
    intro a b h
    simpa [p] using congrArg Complex.re h
  have hsum : 2*(∑ y ∈ C, y) ≤ ∑ u ∈ U, weight u := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ y ∈ C, weight (p y) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hm,hz⟩ := (Finset.mem_filter.mp hy).2
        have hcast : (1:ℝ) ≤ (D (p y) : ℝ) := by exact_mod_cast dpos y hm hz
        dsimp only [weight]
        rw [distp y hm, sub_sub_cancel, max_eq_left hm.1]
        exact le_mul_of_one_le_left (by linarith [hm.1]) hcast
      _ = ∑ u ∈ C.image p, weight u := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro u hu'
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu'
        exact inside y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2)
        fun u _ _ => mul_nonneg (by exact_mod_cast hf.divisor_nonneg u)
          (mul_nonneg (by norm_num) (le_max_right ..))
  have avg : circleAverage (fun u => Real.log ‖f u‖) c 1.5 ≤ Real.log K := by
    apply circleAverage_mono_on_of_le_circle
    · have ha : AnalyticOnNhd ℂ f (sphere c |(1.5:ℝ)|) := by
        rw [abs_of_pos (by norm_num : (0:ℝ)<1.5)]
        exact hf.mono sphere_subset_closedBall
      exact ha.meromorphicOn.circleIntegrable_log_norm
    · intro u hu'
      rw [abs_of_pos (by norm_num : (0:ℝ)<1.5)] at hu'
      rcases eq_or_ne (f u) 0 with he | he
      · simp [he,Real.log_nonneg hK]
      · exact Real.log_le_log (norm_pos_iff.mpr he) (hbound u hu')
  exact ph.trans (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory
open scoped ComplexConjugate Topology

theorem translated_pair (F : ℂ → ℂ) (hF : ∀ s ≠ 1, AnalyticAt ℂ F s) {v : ℝ} (hv : 2 ≤ v) :
    AnalyticOnNhd ℂ (fun z : ℂ => (F (z+(v:ℂ)*I)+F (z-(v:ℂ)*I))/2) (closedBall (2:ℂ) 1.5) := by
  intro s hs
  have hi : |s.im| ≤ 1.5 := by
    have h := Complex.abs_im_le_norm (s-2)
    change |s.im - 0| ≤ _ at h
    rw [sub_zero] at h
    exact h.trans (by simpa [Metric.mem_closedBall,dist_eq_norm] using hs)
  have hj (e : ℂ) (hh : e.im ≠ 0) : e ≠ 1 := by rintro rfl; simp at hh
  have ha : AnalyticAt ℂ F (s+(v:ℂ)*I) := hF _ (hj _ (by
    rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
    linarith [(abs_le.mp hi).1]))
  have hb : AnalyticAt ℂ F (s-(v:ℂ)*I) := hF _ (hj _ (by
    rw [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
    linarith [(abs_le.mp hi).2]))
  have ap : AnalyticAt ℂ (fun z : ℂ => z+(v:ℂ)*I) s := analyticAt_id.add analyticAt_const
  have bp : AnalyticAt ℂ (fun z : ℂ => z-(v:ℂ)*I) s := analyticAt_id.sub analyticAt_const
  have ar : AnalyticAt ℂ (fun z : ℂ => F (z+(v:ℂ)*I)) s := ha.comp (f := fun z : ℂ => z+(v:ℂ)*I) ap
  have br : AnalyticAt ℂ (fun z : ℂ => F (z-(v:ℂ)*I)) s := hb.comp (f := fun z : ℂ => z-(v:ℂ)*I) bp
  change AnalyticAt ℂ (fun z : ℂ => (F (z+(v:ℂ)*I)+F (z-(v:ℂ)*I))/2) s
  exact (ar.add br).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Finset Real Complex

theorem root_sum (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (Real.sqrt i)⁻¹) ≤ 2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    have hp : 0 < Real.sqrt (n+1:ℕ) := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
    have step : (Real.sqrt (n+1:ℕ))⁻¹ ≤ 2*(Real.sqrt (n+1:ℕ)-Real.sqrt n) := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      push_cast at h2 ⊢
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    linarith

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Real Complex Finset Set MeasureTheory
open scoped Topology

theorem finite_dirichlet (A : Finset ℕ) (b : ℕ → ℝ) (s : ℂ)
    (hA : ∀ n ∈ A, n ≠ 0) :
    LSeriesHasSum (fun n => if n ∈ A then (b n : ℂ) else 0) s
      (∑ n ∈ A, (b n : ℂ)*Complex.exp (-s*(Real.log n:ℂ))) := by
  let f := fun n => if n ∈ A then (b n : ℂ) else 0
  have ha : ∀ n ∉ A, LSeries.term f s n = 0 := by
    intro n hn
    by_cases he : n = 0
    · rw [he,LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero he]; simp only [f,ite_eq_right hn,zero_div]
  have h : HasSum (LSeries.term f s) (∑ n ∈ A, LSeries.term f s n) :=
    hasSum_sum_of_ne_finset_zero ha
  have eq : ∑ n ∈ A, LSeries.term f s n = ∑ n ∈ A, (b n : ℂ)*Complex.exp (-s*(Real.log n:ℂ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hA n hn
    rw [LSeries.term_of_ne_zero (hA n hn),show f n = (b n : ℂ) by simp [f,hn],
      Complex.cpow_def_of_ne_zero nz,← Complex.natCast_log,div_eq_mul_inv,← Complex.exp_neg]
    congr 2
    ring
  exact eq ▸ h

private theorem tail_squares (N : ℕ) (hN : 0 < N) :
    (∑' n : ℕ, ((n+N+1:ℕ):ℝ)^(-2:ℝ)) ≤ 1/(N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have anti : AntitoneOn (fun t : ℝ => t^(-2:ℝ)) (Ici (N:ℝ)) := fun _ hx _ _ hab =>
    Real.rpow_le_rpow_of_nonpos (hp.trans_le hx) hab (by norm_num)
  have ht := anti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp)
    (fun _ h => Real.rpow_nonneg (le_of_lt (hp.trans h)) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp] at ht
  convert ht using 1; norm_num [Real.rpow_neg_one,one_div]

theorem series_gap {s : ℂ} (hs : s.re = 2) (N : ℕ) (hN : 0 < N)
    (f μ : ℕ → ℂ) (gap : ∀ n ≤ N, f n = μ n)
    (dif : ∀ n, ‖(f-μ) n‖ ≤ 2.5) (hsm : Summable (LSeries.term (f-μ) s)) :
    ‖∑' n, LSeries.term (f-μ) s n‖ ≤ 2.5*(1/(N:ℝ)) := by
  let a := LSeries.term (f-μ) s
  have tail : (∑' n, a n) = ∑' n : ℕ, a (n+(N+1)) := by
    rw [← hsm.sum_add_tsum_nat_add (N+1),Finset.sum_eq_zero,zero_add]
    intro n hn
    have hg := gap n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    by_cases h : n = 0
    · simp [h]
    · rw [LSeries.term_of_ne_zero h,Pi.sub_apply]
      simp only [hg,sub_self,zero_div]
  have hb (n : ℕ) : ‖a (n+(N+1))‖ ≤ 2.5*((n+N+1:ℕ):ℝ)^(-2:ℝ) := by
    dsimp only [a]
    rw [show n+(N+1) = n+N+1 by omega,LSeries.norm_term_eq,ite_eq_right (by omega),hs]
    rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (dif _) (by positivity)
  have hsc := hsm.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n+(N+1)))
  have hsr := (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).comp_injective
    (fun a b h => Nat.add_right_cancel (Nat.add_right_cancel h) : Function.Injective (fun n : ℕ => n+N+1))
  have H : ‖∑' n, a n‖ ≤ 2.5*(1/(N:ℝ)) := by
    rw [tail]
    calc
      _ ≤ _ := norm_tsum_le_tsum_norm hsc.norm
      _ ≤ ∑' n : ℕ, 2.5*((n+N+1:ℕ):ℝ)^(-2:ℝ) :=
        hsc.norm.tsum_le_tsum hb (hsr.mul_left _)
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tail_squares N hN) (by norm_num)
  exact H

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Complex Real Set MeasureTheory Filter
open scoped Interval Topology

-- Lift from an arbitrary endpoint without assuming a single analytic
-- logarithm throughout the rectangle.

theorem log_lift {a b t₀ : ℝ} (hab : a ≤ b) (h₀ : t₀ ∈ Icc a b)
    (f g : ℝ → ℂ) (hg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f t*g t) t)
    (v : ℂ) (hv : Complex.exp v = f t₀) :
    ∃ P : ℝ → ℂ, P t₀ = v ∧ (∀ t ∈ Icc a b, HasDerivAt P (g t) t) ∧
      ∀ t ∈ Icc a b, Complex.exp (P t) = f t := by
  let G := IccExtend hab (fun x : Icc a b => g x)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).Icc_extend'
  have hG (t : ℝ) (ht : t ∈ Icc a b) : G t = g t := IccExtend_of_mem _ _ ht
  let P := fun t => v+∫ y in t₀..t, G y
  have hP₀ : P t₀ = v := by simp [P]
  have hP (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt P (g t) t := by
    rw [← hG t ht]
    exact ((cG.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add v
  refine ⟨P,hP₀,hP,?_⟩
  let D := fun t => f t * Complex.exp (-P t)
  have dD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt D 0 t := by
    have hd := (df t ht).mul (hP t ht).neg.cexp
    convert hd using 1
    ring
  intro t ht
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t) (f := D)
    (f' := fun _ => 0) (fun y hy => dD y (Set.uIcc_subset_Icc h₀ ht hy)) intervalIntegrable_const
  have eq : D t = D t₀ := sub_eq_zero.mp (by simpa using hh.symm)
  have hv' : D t₀ = 1 := by simp only [D,hP₀,← hv,Complex.exp_neg,mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have he := eq.trans hv'
  change f t*Complex.exp (-P t) = 1 at he
  rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at he
  exact he.symm

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Complex Real Set MeasureTheory Filter Complex.HadamardThreeLines
open scoped Interval Topology ComplexConjugate

def halfPlane : Set ℂ := Complex.re ⁻¹' Set.Ioi 0

private theorem shift_mem {z : ℂ} (h : z ∈ halfPlane) (t : ℝ) :
    z+(t:ℂ)*I ∈ halfPlane := by simpa [halfPlane] using h

theorem line_cont {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F halfPlane)
    {z : ℂ} (hz : z ∈ halfPlane) : Continuous (fun t : ℝ => F (z+t*I)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hf _ (shift_mem hz t)).continuousAt.comp (f := fun v : ℝ => z+v*I) (by fun_prop : ContinuousAt (fun v : ℝ => z+v*I) t)

private theorem pairing_diff {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F halfPlane)
    {w : ℂ} (hw : w ∈ halfPlane) (a b : ℝ) {z : ℂ} (hz : z ∈ halfPlane) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F (y+t*I)*conj (F (w+t*I))) z := by
  let g (v : ℂ) (t : ℝ) := F (v+t*I)*conj (F (w+t*I))
  let U : Set (ℂ × ℝ) := halfPlane ×ˢ Set.uIcc a b
  let k (p : ℂ × ℝ) : ℂ := p.1+p.2*I
  have mapU : MapsTo k U halfPlane := fun p hp => shift_mem hp.1 p.2
  have ck : Continuous k := by dsimp [k]; fun_prop
  have ch : Continuous (fun p : ℂ × ℝ => conj (F (w+p.2*I))) :=
    Complex.continuous_conj.comp (f := fun p : ℂ × ℝ => F (w+p.2*I)) ((line_cont hf hw).comp (f := Prod.snd) continuous_snd)
  have dg {v : ℂ} (hv : v ∈ halfPlane) (t : ℝ) :
      HasDerivAt (fun y => g y t) (deriv F (v+t*I)*conj (F (w+t*I))) v := by
    exact ((hf _ (shift_mem hv t)).differentiableAt.hasDerivAt.comp_add_const v ((t:ℂ)*I)).mul_const _
  apply (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (f := g)
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz) ?_ ?_ ?_).differentiableAt
  · exact (hf.continuousOn.comp ck.continuousOn mapU).mul ch.continuousOn
  · intro t ht v hv
    exact (dg hv t).differentiableAt.differentiableWithinAt
  · have hd := (hf.deriv.continuousOn.comp ck.continuousOn mapU).mul ch.continuousOn
    let L := ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)
    exact (L.continuous.continuousOn.comp hd (fun _ _ => Set.mem_univ _)).congr
      (fun p hp => by rw [(dg hp.1 p.2).hasFDerivAt.fderiv]; ext; simp [L,k,ContinuousLinearMap.toSpanSingleton])

-- A real exponential tilt equal to one at the target lets the two edge
-- budgets use a common constant. All vertical translates must obey the bound.

theorem finite_window_three_lines {F : ℂ → ℂ} {l m r a b C : ℝ}
    (hf : AnalyticOnNhd ℂ F halfPlane) (hl : 0 < l) (hm : l ≤ m) (hr : m ≤ r)
    (hlr : l < r) (hab : a ≤ b) (hC : 0 < C)
    (hbound : ∃ K, ∀ z : ℂ, z.re ∈ Icc l r → ‖F z‖ ≤ K)
    (edges : ∀ z : ℂ, z.re = l ∨ z.re = r → (∫ t in a..b, ‖F (z+t*I)‖^2) ≤ C) :
    (∫ t in a..b, ‖F ((m:ℂ)+t*I)‖^2) ≤ C := by
  let w : ℂ := m
  have hw : w ∈ halfPlane := hl.trans_le hm
  let G (z : ℂ) := ∫ t in a..b, F (z+t*I)*conj (F (w+t*I))
  let A := ∫ t in a..b, ‖F (w+t*I)‖^2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have cpos : 0 < (C+A)/2 := by positivity
  have memH {z : ℂ} (hz : z ∈ verticalClosedStrip l r) : z ∈ halfPlane := hl.trans_le hz.1
  have subc : closure (verticalStrip l r) ⊆ verticalClosedStrip l r :=
    closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DiffContOnCl ℂ G (verticalStrip l r) :=
    ⟨fun z hz => (pairing_diff hf hw a b (hl.trans hz.1 : 0 < z.re)).differentiableWithinAt,
     fun z hz => (pairing_diff hf hw a b (memH (subc hz))).continuousAt.continuousWithinAt⟩
  obtain ⟨K,hK⟩ := hbound
  have shift {z : ℂ} (hz : z.re ∈ Icc l r) (t : ℝ) : (z+t*I).re ∈ Icc l r := by simpa using hz
  have hB : BddAbove ((norm ∘ G) '' verticalClosedStrip l r) := by
    refine ⟨K*K*|b-a|,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (hK _ (shift hz t)) (hK _ (shift (z := w) ⟨hm,hr⟩ t)) (norm_nonneg _)
        ((norm_nonneg _).trans (hK _ hz))
  have edge {z : ℂ} (hz : z.re = l ∨ z.re = r) : ‖G z‖ ≤ (C+A)/2 := by
    have hpos : z ∈ halfPlane := by rcases hz with h|h <;> change 0 < z.re <;> linarith
    have f := line_cont hf hpos
    have g := line_cont hf hw
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      ((f.mul (Complex.continuous_conj.comp g)).norm.intervalIntegrable a b)
      (((f.norm.pow 2).add (g.norm.pow 2)).div_const 2 |>.intervalIntegrable a b)
      (fun t _ => show ‖F (z+t*I)*conj (F (w+t*I))‖ ≤ (‖F (z+t*I)‖^2+‖F (w+t*I)‖^2)/2 by
        rw [norm_mul,Complex.norm_conj]; nlinarith [sq_nonneg (‖F (z+t*I)‖-‖F (w+t*I)‖)])
    simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply,Function.comp_apply] at h
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (f := fun t : ℝ => ‖F (z+t*I)‖^2)
      (g := fun t : ℝ => ‖F (w+t*I)‖^2) ((f.norm.pow 2).intervalIntegrable a b) ((g.norm.pow 2).intervalIntegrable a b)] at h
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (h.trans (by dsimp [A]; linarith [edges z hz]))
  have h := norm_le_interp_of_mem_verticalClosedStrip' (f := G) (z := w) hlr ⟨hm,hr⟩ hd hB
    (fun _ hz => edge (Or.inl hz)) (fun _ hz => edge (Or.inr hz))
  rw [← Real.rpow_add cpos,sub_add_cancel,Real.rpow_one] at h
  have hGA : G w = (A:ℂ) := by
    dsimp [G,A]
    simp_rw [Complex.mul_conj,← Complex.sq_norm]
    exact intervalIntegral.integral_ofReal
  rw [hGA,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at h
  change A ≤ C
  linarith

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open Complex Real Set MeasureTheory TernaryGoldbach.Explicit
open scoped Interval Topology

theorem exp_half_cap : 1.0004 * Real.exp (1/2) < 1.65 := by
  have h : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9,sq_nonneg (Real.exp (1/2)-1.649)]

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Complex Real MeasureTheory Set

private theorem gaussian_phase {b : ℝ} (hb : 0 < b) (c k : ℝ) :
    -(b:ℂ)*c^2-(2*(b:ℂ)*c+k*I)^2/(4 * -(b:ℂ)) =
      ((-(k^2/(4*b)):ℝ):ℂ)+(c:ℂ)*k*I := by
  have hbc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  push_cast
  field_simp [hbc]
  linear_combination (k:ℂ)^2 * Complex.I_sq

-- Fourier kernel with the phase from the translated Gaussian kept explicit.

theorem gaussian_pair {b : ℝ} (hb : 0 < b) (c k : ℝ) :
    (∫ t : ℝ, Complex.exp (-(b:ℂ)*((t:ℂ)-(c:ℂ))^2+(k:ℂ)*(t:ℂ)*I)) =
      ((Real.sqrt (Real.pi/b):ℝ):ℂ)*Complex.exp (((-(k^2/(4*b)):ℝ):ℂ)+(c:ℂ)*k*I) := by
  have h := integral_cexp_quadratic (b := -(b:ℂ)) (by simpa using hb)
    (2*(b:ℂ)*c+k*I) (-(b:ℂ)*c^2)
  have eq (t : ℝ) : -(b:ℂ)*((t:ℂ)-(c:ℂ))^2+(k:ℂ)*(t:ℂ)*I =
      -(b:ℂ)*t^2+(2*(b:ℂ)*c+k*I)*t+(-(b:ℂ)*c^2) := by ring
  calc _ = ∫ t : ℝ, Complex.exp (-(b:ℂ)*t^2+(2*(b:ℂ)*c+k*I)*t+(-(b:ℂ)*c^2)) :=
         integral_congr_ae (Filter.Eventually.of_forall (fun t => congrArg Complex.exp (eq t)))
       _ = _ := by
         rw [h,neg_neg,gaussian_phase hb c k]
         congr 1
         rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
         push_cast; rfl

private noncomputable def logKernel (a : ℝ) (n : ℕ) (x : ℝ) :=
  Real.exp (-a*(Real.log x-Real.log n)^2)

private theorem log_kernel_mass {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (logKernel a n) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), logKernel a n x) = n*Real.exp (1/(4*a))*Real.sqrt (Real.pi/a) := by
  have nz : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let d := Real.log n + 1/(2*a)
  have eq (x : ℝ) : Real.exp x • logKernel a n (Real.exp x) =
      ((n:ℝ)*Real.exp (1/(4*a)))*Real.exp (-a*(x-d)^2) := by
    simp only [smul_eq_mul,logKernel,Real.log_exp]
    conv_rhs => lhs; lhs; rw [← Real.exp_log nz]
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1; dsimp [d]; field
  constructor
  · rw [← integrable_comp_exp]; simp_rw [eq]
    exact ((integrable_exp_neg_mul_sq ha).comp_sub_right d).const_mul _
  · rw [← integral_comp_exp]; simp_rw [eq]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a*x^2)),integral_gaussian]

theorem gaussian_row {a : ℝ} (ha : 0 < a) {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    (∑ m ∈ (Finset.Icc 1 N).erase n, Real.exp (-a*(Real.log m-Real.log n)^2)) ≤
      n*Real.exp (1/(4*a))*Real.sqrt (Real.pi/a) := by
  let f := logKernel a n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < n := by linarith
  have m₁ : MonotoneOn f (Set.Icc 1 (n:ℝ)) := by
    intro x hx y hy h
    apply Real.exp_le_exp.mpr
    have e := Real.log_le_log (by linarith [hx.1] : 0 < x) h
    have u := Real.log_le_log (by linarith [hy.1] : 0 < y) hy.2
    exact mul_le_mul_of_nonpos_left (by nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2*Real.log n-Real.log x-Real.log y by linarith)]) (neg_nonpos.mpr ha.le)
  have m₂ : AntitoneOn f (Set.Icc (n:ℝ) N) := by
    intro x hx y hy h
    apply Real.exp_le_exp.mpr
    have e := Real.log_le_log (hp.trans_le hx.1) h
    have u := Real.log_le_log hp hx.1
    exact mul_le_mul_of_nonpos_left (by nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ Real.log x+Real.log y-2*Real.log n by linarith)]) (neg_nonpos.mpr ha.le)
  have e : (Finset.Icc 1 N).erase n = Finset.Ico 1 n ∪ Finset.Ico (n+1) (N+1) := by
    ext m; simp; omega
  have dis : Disjoint (Finset.Ico 1 n) (Finset.Ico (n+1) (N+1)) := by
    apply Finset.disjoint_left.mpr; intro m hm hm'; simp at hm hm'; omega
  change (∑ m ∈ (Finset.Icc 1 N).erase n, f m) ≤ _
  rw [e,Finset.sum_union dis,← Finset.sum_Ico_add (fun m : ℕ => f m) n N 1]
  simp only [Nat.add_comm 1]
  have a₁ : (∑ x ∈ Finset.Ico 1 n, f x) ≤ ∫ x in (1:ℝ)..n, f x :=
    MonotoneOn.sum_le_integral_Ico hn (by simpa only [Nat.cast_one] using m₁)
  have a₂ := m₂.sum_le_integral_Ico hN
  have il : IntervalIntegrable f volume 1 n := MonotoneOn.intervalIntegrable (Set.uIcc_of_le hn' ▸ m₁)
  have ir : IntervalIntegrable f volume n N := AntitoneOn.intervalIntegrable (Set.uIcc_of_le hN' ▸ m₂)
  have ca := intervalIntegral.integral_add_adjacent_intervals il ir
  have mass := log_kernel_mass ha hn
  calc _ ≤ (∫ x in (1:ℝ)..n, f x)+(∫ x in (n:ℝ)..N, f x) := add_le_add a₁ a₂
       _ = ∫ x in (1:ℝ)..N, f x := ca
       _ ≤ ∫ x in Ioi (0:ℝ), f x := by
         rw [intervalIntegral.integral_of_le (hn'.trans hN')]
         exact setIntegral_mono_set mass.1 (Filter.Eventually.of_forall (fun x : ℝ => (Real.exp_pos (-a*(Real.log x-Real.log n)^2)).le))
           (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).eventuallySubset
       _ = _ := mass.2

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Complex Real MeasureTheory Set Finset
open scoped ComplexConjugate

noncomputable def wave (S : Finset ℕ) (A : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S, A n * Complex.exp (-(Real.log n:ℂ)*t*I)

private theorem schur_sum (S : Finset ℕ) (A : ℕ → ℂ) (K : ℕ → ℕ → ℝ)
    (hs : ∀ n m, K n m = K m n) (hp : ∀ n m, 0 ≤ K n m) :
    (∑ n ∈ S, ∑ m ∈ S, ‖A n‖*‖A m‖*K n m) ≤ ∑ n ∈ S, ‖A n‖^2*∑ m ∈ S, K n m := by
  let r n m := ‖A n‖^2 * K n m
  have symm : (∑ n ∈ S, ∑ m ∈ S, r m n) = ∑ n ∈ S, ∑ m ∈ S, r n m := Finset.sum_comm
  have e : (∑ n ∈ S, ∑ m ∈ S, (r n m+r m n)) = 2*∑ n ∈ S, ‖A n‖^2*∑ m ∈ S, K n m := by
    simp_rw [Finset.sum_add_distrib]; rw [symm]
    rw [← two_mul]; congr 1; apply Finset.sum_congr rfl; intro n _; exact (Finset.mul_sum ..).symm
  have h : (∑ n ∈ S, ∑ m ∈ S, 2*(‖A n‖*‖A m‖*K n m)) ≤ ∑ n ∈ S, ∑ m ∈ S, (r n m+r m n) := by
    apply Finset.sum_le_sum; intro n _
    apply Finset.sum_le_sum; intro m _
    dsimp [r]; rw [hs m n]
    nlinarith [mul_nonneg (sq_nonneg (‖A n‖-‖A m‖)) (hp n m)]
  rw [e] at h; simp_rw [← Finset.mul_sum] at h; linarith

private theorem gaussian_gram (S : Finset ℕ) (A : ℕ → ℂ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ t : ℝ, ‖wave S A t‖^2*Real.exp (-b*(t-c)^2)) ≤
      Real.sqrt (Real.pi/b)*∑ n ∈ S, ‖A n‖^2*
        ∑ m ∈ S, Real.exp (-(1/(4*b))*(Real.log m-Real.log n)^2) := by
  let K (n m : ℕ) := Real.exp (-(1/(4*b))*(Real.log m-Real.log n)^2)
  let P (n m : ℕ) (t : ℝ) := (A n*conj (A m)) *
    Complex.exp (-(b:ℂ)*((t:ℂ)-c)^2+((Real.log m-Real.log n:ℝ):ℂ)*t*I)
  let W (t : ℝ) := Real.exp (-b*(t-c)^2)
  have intW : Integrable W := (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have pn (n m : ℕ) (t : ℝ) : ‖P n m t‖ = (‖A n‖*‖A m‖)*W t := by
    simp [P,W,Complex.norm_exp,pow_two,Complex.mul_re,Complex.mul_im,-Complex.natCast_log]
  have pInt (n m : ℕ) : Integrable (P n m) := by
    apply (intW.const_mul (‖A n‖*‖A m‖)).mono' (by dsimp [P]; fun_prop)
    exact Filter.Eventually.of_forall (fun t => (pn n m t).le)
  have pMean (n m : ℕ) : ‖∫ t : ℝ, P n m t‖ = Real.sqrt (Real.pi/b)*(‖A n‖*‖A m‖*K n m) := by
    dsimp only [P]; rw [integral_const_mul,gaussian_pair hb]
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp]
    simp [K,-Complex.natCast_log,-Complex.ofReal_sub,-Complex.ofReal_pow,-Complex.ofReal_div,← Complex.ofReal_mul]; ring_nf
  have point (t : ℝ) : ((‖wave S A t‖^2*W t : ℝ):ℂ) = ∑ n ∈ S, ∑ m ∈ S, P n m t := by
    rw [Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
    simp only [wave,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n hn
    apply Finset.sum_congr rfl; intro m hm
    dsimp [P,W]; rw [Complex.ofReal_exp,← Complex.exp_conj]
    simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    simp only [← Complex.natCast_log]
    calc _ = (A n*conj (A m))*(Complex.exp (-(Real.log n:ℂ)*t*I)*
        Complex.exp (-(Real.log m:ℂ)*t*(-I))*Complex.exp (-(b:ℂ)*((t:ℂ)-c)^2)) := by ring
         _ = _ := by rw [← Complex.exp_add,← Complex.exp_add]; congr 2; ring
  have eq : (((∫ t : ℝ, ‖wave S A t‖^2*W t):ℝ):ℂ) = ∑ n ∈ S, ∑ m ∈ S, ∫ t : ℝ, P n m t := by
    rw [← integral_complex_ofReal (μ := volume) (f := fun t : ℝ => ‖wave S A t‖^2*W t)]; simp_rw [point]
    rw [integral_finsetSum S (fun n _ => integrable_finsetSum S (fun m _ => pInt n m))]
    simp_rw [integral_finsetSum S (fun m _ => pInt _ m)]
  have h := norm_sum_le S (fun n => ∑ m ∈ S, ∫ t : ℝ, P n m t)
  rw [← eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))] at h
  have symm (n m : ℕ) : K n m = K m n := by dsimp [K]; congr 1; ring
  refine h.trans ((Finset.sum_le_sum (fun n _ => norm_sum_le S (fun m => ∫ t : ℝ, P n m t))).trans ?_)
  simp_rw [pMean,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (schur_sum S A K symm (fun _ _ => (Real.exp_pos _).le))
    (Real.sqrt_nonneg _)

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Complex Real MeasureTheory Finset

theorem wave_mean (N : ℕ) (A : ℕ → ℂ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ t : ℝ, ‖wave (Finset.Icc 1 N) A t‖^2*Real.exp (-b*(t-c)^2)) ≤
      Real.sqrt (Real.pi/b)*(∑ n ∈ Finset.Icc 1 N, ‖A n‖^2) +
        (2*Real.pi*Real.exp b)*(∑ n ∈ Finset.Icc 1 N, n*‖A n‖^2) := by
  let a := 1/(4*b)
  let S := Finset.Icc 1 N
  have ha : 0 < a := by dsimp [a]; positivity
  let K (n m : ℕ) := Real.exp (-a*(Real.log m-Real.log n)^2)
  have row {n : ℕ} (hn : n ∈ S) :
      (∑ m ∈ S, K n m) ≤ 1+n*(Real.exp b*Real.sqrt (Real.pi/a)) := by
    rw [← Finset.sum_erase_add _ _ hn,show K n n = 1 by simp [K]]
    have h := gaussian_row ha (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    rw [show 1/(4*a) = b by dsimp [a]; field] at h
    dsimp only [K]; linarith
  have root : Real.sqrt (Real.pi/b)*Real.sqrt (Real.pi/a) = 2*Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : Real.pi/b*(Real.pi/a) = (2*Real.pi)^2 := by dsimp [a]; field
    rw [h,Real.sqrt_sq (by positivity)]
  have f := gaussian_gram S A hb c
  refine f.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (row hn) (sq_nonneg ‖A n‖))) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  linear_combination (n:ℝ)*‖A n‖^2*Real.exp b * root

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Real Complex Finset

noncomputable def smallDivSum (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 100).filter (fun k => k ∣ n), (k:ℝ)⁻¹

private theorem smallDiv_nonneg (n : ℕ) : 0 ≤ smallDivSum n :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem smallDiv_le_six (n : ℕ) : smallDivSum n ≤ 6 := by
  have h := harmonic_le_one_add_log 100
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have l : Real.log (100:ℝ) ≤ 5 := by
    rw [show (100:ℝ) = (2*5)^2 by norm_num,Real.log_pow,Real.log_mul (by norm_num) (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have b : (∑ k ∈ Finset.Icc 1 (100:ℕ), (k:ℝ)⁻¹) ≤ 6 := by linarith
  unfold smallDivSum
  apply le_trans _ b
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity)

private theorem recip_square_sum (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (N+1), ((k:ℝ)⁻¹)^2) ≤ 2-1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N+1+1)]
    push_cast
    have h : (((N:ℝ)+1+1)⁻¹)^2 ≤ 1/((N:ℝ)+1)-1/((N:ℝ)+1+1) := by
      field_simp
      nlinarith
    linarith

end StageTwoBand.Row28

namespace StageTwoBand.Row28
open Real Finset

theorem smallDiv_square_mean (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (smallDivSum n)^2) ≤ 12*(N:ℝ) := by
  let K := Finset.Icc 1 (100:ℕ)
  have total : (∑ n ∈ Finset.Icc 1 N, smallDivSum n) =
      ∑ k ∈ K, ((N/k:ℕ):ℝ)*(k:ℝ)⁻¹ := by
    simp only [smallDivSum,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have ss : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
    rw [ss,Nat.Ioc_filter_dvd_card_eq_div]
  have b (k : ℕ) (hk : k ∈ K) : ((N/k:ℕ):ℝ)*(k:ℝ)⁻¹ ≤ (N:ℝ)*((k:ℝ)⁻¹)^2 := by
    have kp : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have q : ((N/k:ℕ):ℝ)*(k:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
    field_simp
    exact q
  have recips : (∑ k ∈ K, ((k:ℝ)⁻¹)^2) ≤ 2 :=
    (recip_square_sum 99).trans (by norm_num)
  have avg : (∑ n ∈ Finset.Icc 1 N, smallDivSum n) ≤ 2*N := by
    rw [total]
    calc _ ≤ ∑ k ∈ K, (N:ℝ)*((k:ℝ)⁻¹)^2 := Finset.sum_le_sum b
         _ = _ := (Finset.mul_sum ..).symm
         _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left recips (Nat.cast_nonneg N)]
  have sq (n : ℕ) : (smallDivSum n)^2 ≤ 6*smallDivSum n := by
    simpa only [sq] using mul_le_mul_of_nonneg_right (smallDiv_le_six n) (smallDiv_nonneg n)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, 6*smallDivSum n := Finset.sum_le_sum (fun n _ => sq n)
       _ = _ := (Finset.mul_sum ..).symm
       _ ≤ _ := by linarith

end StageTwoBand.Row28

namespace Band2500

open Finset

/-- The finite quadratic identity after writing the gcd kernel as a divisor sum. -/
theorem divisor_diagonal (D G : Finset ℕ) (u phi : ℕ → ℝ) :
    (∑ i ∈ D, ∑ j ∈ D, ∑ g ∈ G,
      if g ∣ i ∧ g ∣ j then phi g * u i * u j else 0) =
      ∑ g ∈ G, phi g * (∑ i ∈ D, if g ∣ i then u i else 0)^2 := by
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : g ∣ i <;> by_cases hj : g ∣ j <;> simp [hi,hj,mul_assoc]

/-- A mask on the prime divisors gives the signed transform of one harmonic summand. -/
theorem subset_transform {P g : Finset ℕ} (hg : g ⊆ P) (q : ℕ → ℝ) :
    (∑ d ∈ P.powerset, if g ⊆ d then ∏ p ∈ d, -q p else 0) =
      (-1 : ℝ)^g.card * (∏ p ∈ g, q p) * ∏ p ∈ P \ g, (1-q p) := by
  classical
  let v (p : ℕ) : ℝ := if p ∈ g then 0 else 1
  have h : (∑ d ∈ P.powerset, if g ⊆ d then ∏ p ∈ d, -q p else 0) =
      ∏ p ∈ P, (-q p + v p) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : g ⊆ d
    · have hv : (∏ p ∈ P \ d, v p) = 1 := Finset.prod_eq_one fun p hp =>
        ite_eq_right (fun hpg => (Finset.mem_sdiff.mp hp).2 (hd hpg))
      simp [hd,hv]
    · obtain ⟨p,hpg,hpd⟩ := Finset.not_subset.mp hd
      have hv : (∏ i ∈ P \ d, v i) = 0 := Finset.prod_eq_zero
        (Finset.mem_sdiff.mpr ⟨hg hpg,hpd⟩) (by simp [v,hpg])
      simp [hd,hv]
  rw [h, ← Finset.prod_sdiff hg, mul_comm]
  have hin : (∏ p ∈ g, (-q p + v p)) = ∏ p ∈ g, -q p :=
    Finset.prod_congr rfl fun p hp => by simp [v,hp]
  have hout : (∏ p ∈ P \ g, (-q p + v p)) = ∏ p ∈ P \ g, (1-q p) :=
    Finset.prod_congr rfl fun p hp => by simp [v,(Finset.mem_sdiff.mp hp).2,sub_eq_add_neg,add_comm]
  rw [hin,hout,Finset.prod_neg]

/-- Signed divisor transform of any finite mixture, before taking absolute values. -/
theorem mixture_transform {P g K : Finset ℕ} (hg : g ⊆ P) (q : ℕ → ℕ → ℝ) (a : ℕ → ℝ) :
    (∑ d ∈ P.powerset, if g ⊆ d then
      ∑ k ∈ K, a k * ∏ p ∈ d, -q k p else 0) =
    (-1 : ℝ)^g.card * ∑ k ∈ K, a k * ((∏ p ∈ g, q k p) * ∏ p ∈ P \ g, (1-q k p)) := by
  classical
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h := congrArg (a k * ·) (subset_transform hg (q k))
  rw [Finset.mul_sum] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  · ring

/-- The l1 norm is exactly the mass of a nonnegative mixture of harmonic summands. -/
theorem mixture_norm (P K : Finset ℕ) (q : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ K, 0 ≤ a k) (hq : ∀ k ∈ K, ∀ p ∈ P, q k p ∈ Set.Icc 0 1) :
    (∑ g ∈ P.powerset, |∑ d ∈ P.powerset, if g ⊆ d then
      ∑ k ∈ K, a k * ∏ p ∈ d, -q k p else 0|) = ∑ k ∈ K, a k := by
  classical
  calc
    _ = ∑ g ∈ P.powerset, ∑ k ∈ K,
        a k * ((∏ p ∈ g, q k p) * ∏ p ∈ P \ g, (1-q k p)) := by
      apply Finset.sum_congr rfl
      intro g hg
      have hs := Finset.mem_powerset.mp hg
      rw [mixture_transform hs, abs_mul, abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      apply abs_of_nonneg
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (ha k hk) (mul_nonneg
        (Finset.prod_nonneg fun p hp => (hq k hk p (hs hp)).1)
        (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hq k hk p (Finset.mem_sdiff.mp hp).1).2))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, ← Finset.prod_add]
      simp

end Band2500

namespace Band2500

open Real Finset Nat

theorem prime_sum_bound (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primesLE, Real.log p / ((p : ℝ)-1)) ≤ Real.log n + 9 := by
  have hpFac : n.factorial.primeFactors = n.primesLE := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp,hd,_⟩
      have h := hp.dvd_factorial.mp hd
      tauto
    · intro h
      have hp : p.Prime := by tauto
      exact ⟨hp,hp.dvd_factorial.mpr (by tauto),Nat.factorial_ne_zero _⟩
  have hpProd := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [hpFac] at hpProd
  have hlog : (∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ)*Real.log p) =
      Real.log (n.factorial : ℝ) := by
    have he : (∏ p ∈ n.primesLE, (p:ℝ)^(n.factorial.factorization p)) = n.factorial := by
      exact_mod_cast hpProd.symm
    rw [← he,Real.log_prod]
    · simp [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)
  have step (p : ℕ) (hp : p ∈ n.primesLE) :
      (n:ℝ)*(Real.log p / ((p:ℝ)-1)) ≤
        (n.factorial.factorization p : ℝ)*Real.log p +
          ((p.log n : ℝ)*Real.log p + Real.log p) := by
    have h := Nat.prime_of_mem_primesLE hp
    have hdigits := List.sum_le_length_nsmul (p.digits n) (p-1)
      (fun x hx => Nat.le_pred_of_lt (Nat.digits_lt_base h.one_lt hx))
    rw [Nat.length_digits p n h.one_lt hn.ne',nsmul_eq_mul] at hdigits
    have hfac := Nat.sub_one_mul_factorization_factorial (n := n) h
    have hnat : n ≤ (p-1)*(n.factorial.factorization p) + (p.log n+1)*(p-1) := by
      rw [hfac]
      exact (show n ≤ n-(p.digits n).sum+(p.digits n).sum by omega).trans
        (Nat.add_le_add_left hdigits _)
    have hp1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
    have hre : (n:ℝ) ≤ ((p:ℝ)-1)*(n.factorial.factorization p) +
        ((p.log n:ℝ)+1)*((p:ℝ)-1) := by
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub h.one_le]
      exact_mod_cast hnat
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hre (Real.log_nonneg hp1.le)]
  have hs := Finset.sum_le_sum step
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,hlog,
    ← Chebyshev.psi_eq_sum_mul_log_prime,← Chebyshev.theta_eq_sum_primesLE_log] at hs
  have hfac : Real.log (n.factorial:ℝ) ≤ (n:ℝ)*Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast n.factorial_le_pow)
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hfour : Real.log 4 < 2 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  nlinarith only [hs,hfac,htheta,hpsi,mul_lt_mul_of_pos_right hfour hn',hn']

theorem low_gap {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0)
    (ht : |ρ.im| ≤ 1000) : 1/55 ≤ 1-ρ.re := by
  have h := explicit_zero_free_region h0 h1 hz
  have l100 : 4 < Real.log 100 ∧ Real.log 100 < 5 := by
    rw [show (100:ℝ) = 10^2 by norm_num,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,
      Real.log_five_lt_d9,Real.log_five_gt_d9]
  by_cases hs : |ρ.im| ≤ 100
  · have := h.2 hs
    have hle : 1/(55:ℝ) ≤ 1/(9.68*Real.log 100) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · have hm := le_of_not_ge hs
    have lo := Real.log_le_log (by norm_num : (0:ℝ)<100) hm
    have hi := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<100) hm) ht
    have l1000 : Real.log 1000 < 6.91 := by
      rw [show (1000:ℝ) = 10^3 by norm_num,Real.log_pow,Real.log_ten_eq]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
    have := h.1 hm
    have hle : 1/(55:ℝ) ≤ 1/(9.68*(Real.log |ρ.im|-1.25)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

theorem high_gap {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0)
    (ht : 1000 ≤ |ρ.im|) :
    1 / (6.36*(Real.log |ρ.im|-2.4)) ≤ 1-ρ.re := by
  simpa only [show (636/100:ℝ) = 6.36 by norm_num,show (24/10:ℝ) = 2.4 by norm_num] using
    Taskecd192f9Impl.ZfrModA.zeta_zero_free_region_high
      (Taskecd192f9Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero h0 h1 hz) ht

end Band2500

namespace Band2500

open Finset Real

/-- The Euler ratio for primes up to an arbitrary harmonic cutoff. -/
theorem euler_ratio_bound (n : ℕ) (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
    (∏ p ∈ n.primesLE, (1+(1-(p:ℝ)^(-b))/((p:ℝ)-1))) ≤
      Real.exp (b*(Real.log n+9)) := by
  have prime_gt (p : ℕ) (hp : p ∈ n.primesLE) : (1:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  calc
    _ ≤ ∏ p ∈ n.primesLE, Real.exp (b*(Real.log p / ((p:ℝ)-1))) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have h := prime_gt p hp
        have hp0 := Real.rpow_le_one_of_one_le_of_nonpos h.le (neg_nonpos.mpr hb)
        exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hp0) (sub_nonneg.mpr h.le))
      · intro p hp
        have h := prime_gt p hp
        have hp0 : 0 < (p:ℝ) := by linarith
        have he := Real.add_one_le_exp (Real.log (p:ℝ)*(-b))
        rw [← Real.rpow_def_of_pos hp0] at he
        have he' : 1-(p:ℝ)^(-b) ≤ b*Real.log p := by linarith
        have hd := div_le_div_of_nonneg_right he' (sub_nonneg.mpr h.le)
        rw [mul_div_assoc] at hd
        linarith [Real.add_one_le_exp (b*(Real.log p / ((p:ℝ)-1)))]
    _ = Real.exp (b*∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)) := by
      rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (prime_sum_bound n hn) hb)

/-- Dirichlet mass of the multiples of a single modulus. -/
theorem multiples_mass {s : ℝ} (hs : 1 < s) {d : ℕ} (hd : 0 < d) :
    HasSum (fun n : ℕ => if d ∣ n then (n:ℝ)^(-s) else 0)
      ((d:ℝ)^(-s) * ∑' n : ℕ, (n:ℝ)^(-s)) := by
  let f (n : ℕ) : ℝ := if d ∣ n then (n:ℝ)^(-s) else 0
  have inj : Function.Injective (d * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (inj.hasSum_iff (f := f) (fun n hn => ?_)).mp
  · have h := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).hasSum.mul_left ((d:ℝ)^(-s))
    apply h.congr_fun
    intro n
    simp [f,Real.mul_rpow]
  · have hn' : ¬d ∣ n := fun ⟨k,h⟩ => hn ⟨k,h.symm⟩
    simp [f,hn']

/-- Full Dirichlet quadratic form for finite real sieve weights. -/
theorem lcm_moment (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, 0 < d)
    {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (n:ℝ)^(-s)*(∑ d ∈ D, if d ∣ n then w d else 0)^2)
      ((∑' n : ℕ, (n:ℝ)^(-s)) *
        ∑ i ∈ D, ∑ j ∈ D, w i*w j*((i.lcm j:ℕ):ℝ)^(-s)) := by
  classical
  have pair (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ D) :=
    (multiples_mass hs (Nat.lcm_pos (hD i hi) (hD j hj))).mul_left (w i*w j)
  have h := hasSum_sum (s := D) (fun i hi => hasSum_sum (s := D) (pair i hi))
  convert h using 1
  · funext n
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∣ n <;> by_cases hj : j ∣ n <;> simp [Nat.lcm_dvd_iff,hi,hj]
    ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end Band2500

namespace Band2500

def shellHeights : List ℕ := [1000, 517657, 7532922, 44899723, 171278855, 653376984,
  1993948318, 6085047360, 23212613528, 110686366697, 659742156855, 7680409551328,
  272862960717968, 100000000000000000000]

-- Cumulative positive-height masses in units of 10 to the power minus eighteen.
def shellCaps : List ℕ := [0, 2603200, 4283300000, 143170000000, 1214800000000,
  7575300000000, 28864000000000, 94499000000000, 334120000000000, 1217000000000000,
  4385800000000000, 20099000000000000, 141560000000000000, 24820000000000000000]

def shellWeight (i : ℕ) : ℚ :=
  let t : ℚ := (shellHeights[i]?.getD (10^20) : ℕ)
  let δ : ℚ := 5e-14
  let A := 1+2*δ
  min (2*A/t) (8*A^3/(δ^2*t^3))

def shellCap (i : ℕ) : ℚ := (shellCaps[i]?.getD 0 : ℕ)/1e18

private theorem sum_from_steps (f P : ℕ → ℚ) (h0 : P 0 = 0) (n : ℕ)
    (h : ∀ i < n, f i ≤ P (i+1)-P i) : ∑ i ∈ Finset.range n, f i ≤ P n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private def middlePrefix (j : ℕ) : ℚ :=
  let values : List ℕ := [0, 519634237497081851, 2060791681289849762, 5224240464411059364, 9216904192264059031, 15743664975994134131, 21683832740518278930, 28056472103417576103, 36159365380812562240, 44446037628661242121, 51041221786570865604, 56610824655043743553, 60294856658040865808, 60685803756296044075]
  (values[j]?.getD 0:ℕ)/(100000000000000000000000000000000:ℚ)

private theorem middle_step (i : Fin 13) : (shellWeight i-shellWeight ((i:ℕ)+1))*shellCap ((i:ℕ)+1) ≤ middlePrefix ((i:ℕ)+1)-middlePrefix i := by
  fin_cases i <;> norm_num [shellWeight,shellHeights,shellCap,shellCaps,middlePrefix]

theorem middle_budget :
    (∑ j ∈ Finset.range 13, (shellWeight j-shellWeight (j+1))*shellCap (j+1)) +
      shellWeight 13*shellCap 13 < 6.069e-13 := by
  have h := sum_from_steps (fun j => (shellWeight j-shellWeight (j+1))*shellCap (j+1)) middlePrefix (by norm_num [middlePrefix]) 13 (fun i hi => middle_step ⟨i,hi⟩)
  apply lt_of_le_of_lt (add_le_add_left h (shellWeight 13*shellCap 13))
  norm_num [middlePrefix,shellWeight,shellCap,shellHeights,shellCaps]

theorem full_scalar_budget :
    (1.3:ℚ)*(5e-14 + 1.82e-17 + 6.069e-13 + 1.493e-15 + 8e-25) < 9.06304e-13 := by
  norm_num

end Band2500

namespace Band2500

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction

private noncomputable def natPower (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n:ℝ)^s, by simp⟩

noncomputable def jordan (s : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * natPower s

theorem jordan_divisors (s : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, jordan s d = (n:ℝ)^s := by
  rw [← ArithmeticFunction.coe_zeta_mul_apply,jordan,← mul_assoc,
    ArithmeticFunction.coe_zeta_mul_coe_moebius,one_mul]
  exact ite_eq_right hn.ne'

/-- Diagonalization of the full Dirichlet moment for arbitrary finite real weights. -/
theorem selberg_moment (X : ℕ) (w : ℕ → ℝ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (n:ℝ)^(-s)*(∑ i ∈ Icc 1 X, if i ∣ n then w i else 0)^2)
      ((∑' n : ℕ, (n:ℝ)^(-s)) * ∑ g ∈ Icc 1 X, jordan s g *
        (∑ i ∈ Icc 1 X, if g ∣ i then w i*(i:ℝ)^(-s) else 0)^2) := by
  let D := Icc 1 X
  let u (i : ℕ) := w i * (i:ℝ)^(-s)
  have hp (i : ℕ) (hi : i ∈ D) : 0 < i := (mem_Icc.mp hi).1
  have h := lcm_moment D w hp hs
  rw [← divisor_diagonal D D u (jordan s)]
  convert h using 2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have gi : 0 < i.gcd j := Nat.gcd_pos_of_pos_left j (hp i hi)
  have f : D.filter (fun g => g ∣ i ∧ g ∣ j) = (i.gcd j).divisors := by
    ext g
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,gi.ne'⟩
    · rintro ⟨h,_⟩
      have hd := Nat.dvd_gcd h.1 h.2
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd gi,
        (Nat.le_of_dvd gi hd).trans ((Nat.gcd_le_left j (hp i hi)).trans (mem_Icc.mp hi).2)⟩,h⟩
  rw [← Finset.sum_filter,f,← Finset.sum_mul,← Finset.sum_mul,jordan_divisors s gi]
  have il : (0:ℝ) < i := by exact_mod_cast hp i hi
  have jl : (0:ℝ) < j := by exact_mod_cast hp j hj
  have ll : (0:ℝ) < (i.lcm j:ℕ) := by exact_mod_cast Nat.lcm_pos (hp i hi) (hp j hj)
  have gl : (0:ℝ) ≤ (i.gcd j:ℕ) := by positivity
  have e : ((i.gcd j:ℕ):ℝ)^s * ((i.lcm j:ℕ):ℝ)^s = (i:ℝ)^s*(j:ℝ)^s := by
    rw [← Real.mul_rpow gl ll.le,← Real.mul_rpow il.le jl.le]
    congr 1
    exact_mod_cast Nat.gcd_mul_lcm i j
  dsimp only [u]
  rw [Real.rpow_neg il.le,Real.rpow_neg jl.le,Real.rpow_neg ll.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos il s),ne_of_gt (Real.rpow_pos_of_pos jl s),
    ne_of_gt (Real.rpow_pos_of_pos ll s)]
  linear_combination w i * w j * e

end Band2500

namespace Band2500

open Finset

noncomputable def block (T X : ℕ) : ℝ := ∑ k ∈ Ioc T X, (k:ℝ)⁻¹

theorem block_eq_harmonic {T X : ℕ} (h : T ≤ X) :
    block T X = (harmonic X:ℝ)-(harmonic T:ℝ) := by
  have e (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, (k:ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [e,e,← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le T) h,Finset.sum_union]
  · unfold block
    ring
  · exact Finset.disjoint_left.mpr fun k hk hk' =>
      (Finset.mem_Ioc.mp hk').1.not_ge (Finset.mem_Ioc.mp hk).2

theorem block_multiples (T X : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ k ∈ Ioc T X, if d ∣ k then (k:ℝ)⁻¹ else 0) =
      (d:ℝ)⁻¹ * block (T/d) (X/d) := by
  rw [← Finset.sum_filter,block,Finset.mul_sum,eq_comm]
  apply Finset.sum_nbij' (d*·) (·/d)
  · intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp hk'.1,
       by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hk'.2⟩,dvd_mul_right ..⟩
  · intro k hk
    obtain ⟨hk,hdiv⟩ := Finset.mem_filter.mp hk
    have eq := Nat.div_mul_cancel hdiv
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rw [eq]; exact (Finset.mem_Ioc.mp hk).1),
      (Nat.le_div_iff_mul_le hd).mpr (by rw [eq]; exact (Finset.mem_Ioc.mp hk).2)⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hd
  · intro k hk
    rw [mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hk).2]
  · intro k _
    simp [mul_comm]

private noncomputable def primeMask (b : ℝ) (k p : ℕ) : ℝ :=
  if p ∣ k then (p:ℝ)^(-b) else 0

private theorem primeMask_prod {d : Finset ℕ} (hd : ∀ p ∈ d, Nat.Prime p) (b : ℝ) (k : ℕ) :
    (∏ p ∈ d, -primeMask b k p) =
    if (∏ p ∈ d, p) ∣ k then (-1:ℝ)^d.card * ((∏ p ∈ d, p : ℕ):ℝ)^(-b) else 0 := by
  classical
  rw [Finset.prod_neg]
  by_cases h : (∏ p ∈ d, p) ∣ k
  · rw [ite_eq_left h,Nat.cast_prod,← Real.finsetProd_rpow _ _ (by intros; positivity)]
    congr 1
    exact Finset.prod_congr rfl fun p hp =>
      ite_eq_left ((Finset.dvd_prod_of_mem (fun i : ℕ => i) hp).trans h)
  · have hex : ∃ p ∈ d, ¬ p ∣ k := by
      by_contra! hall
      exact h (Finset.prod_primes_dvd k (fun p hp => (hd p hp).prime) hall)
    obtain ⟨p,hp,hpk⟩ := hex
    rw [ite_eq_right h,Finset.prod_eq_zero hp (by simp [primeMask,hpk]),mul_zero]

noncomputable def taperedTerm (T X : ℕ) (b : ℝ) (d : Finset ℕ) : ℝ :=
  let m := ∏ p ∈ d, p
  (-1:ℝ)^d.card * (block (T/m) (X/m) / block T X) * (m:ℝ)^(-(1+b))

theorem taperedTerm_mixture {T X : ℕ} {d : Finset ℕ} (hd : ∀ p ∈ d, Nat.Prime p) (b : ℝ) :
    taperedTerm T X b d =
      ∑ k ∈ Ioc T X, ((k:ℝ)⁻¹ / block T X) * ∏ p ∈ d, -primeMask b k p := by
  let m := ∏ p ∈ d, p
  have hm : 0 < m := Finset.prod_pos fun p hp => (hd p hp).pos
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let c := (-1:ℝ)^d.card * (m:ℝ)^(-b) / block T X
  calc
    _ = c * ((m:ℝ)⁻¹ * block (T/m) (X/m)) := by
      dsimp only [c,taperedTerm]
      change (-1:ℝ)^d.card * _ * (m:ℝ)^(-(1+b)) = _
      rw [show -(1+b) = -1+(-b) by ring,Real.rpow_add hp,Real.rpow_neg_one]
      ring
    _ = _ := by
      rw [← block_multiples T X hm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [primeMask_prod hd]
      change c * (if m ∣ k then _ else _) = _ * (if m ∣ k then _ else _)
      split_ifs <;> dsimp only [c] <;> ring

theorem harmonic_norm {T X : ℕ} (hTX : T < X) {b : ℝ} (hb : 0 ≤ b) :
    (∑ g ∈ X.primesLE.powerset, |∑ d ∈ X.primesLE.powerset,
      if g ⊆ d then taperedTerm T X b d else 0|) = 1 := by
  classical
  have hD : 0 < block T X := Finset.sum_pos
    (fun k hk => inv_pos.mpr (by exact_mod_cast (Nat.zero_le T).trans_lt (Finset.mem_Ioc.mp hk).1))
    ⟨X,Finset.mem_Ioc.mpr ⟨hTX,le_rfl⟩⟩
  have e (g : Finset ℕ) : (∑ d ∈ X.primesLE.powerset, if g ⊆ d then taperedTerm T X b d else 0) =
      ∑ d ∈ X.primesLE.powerset, if g ⊆ d then
        ∑ k ∈ Ioc T X, ((k:ℝ)⁻¹/block T X)*∏ p ∈ d, -primeMask b k p else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [taperedTerm_mixture (fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hd hp))]
  simp_rw [e]
  rw [mixture_norm,← Finset.sum_div,← block,div_self hD.ne']
  · intro k _
    positivity
  · intro k _ p hp
    have h := Nat.prime_of_mem_primesLE hp
    dsimp [primeMask]
    split_ifs
    · exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.one_le) (neg_nonpos.mpr hb)⟩
    · exact ⟨le_rfl,zero_le_one⟩

end Band2500

namespace Band2500

open Real Finset

/-- A finite harmonic sum with arbitrary nonnegative local factors, enlarged to its Euler product. -/
theorem smooth_harmonic_bound (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, Nat.Prime p → 0 ≤ a p) :
    (∑ n ∈ Icc 1 X, (∏ p ∈ n.primeFactors, a p)/(n:ℝ)) ≤
      ∏ p ∈ X.primesLE, (1+a p/((p:ℝ)-1)) := by
  classical
  let f (n : ℕ) := (∏ p ∈ n.primeFactors, a p)/(n:ℝ)
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg
    (Finset.prod_nonneg fun p hp => ha p (Nat.prime_of_mem_primeFactors hp)) (Nat.cast_nonneg _)
  have unit : f 1 = 1 := by simp [f]
  have mult {i j : ℕ} (h : i.Coprime j) : f (i*j) = f i*f j := by
    simp only [f,h.primeFactors_mul,Finset.prod_union h.disjoint_primeFactors,Nat.cast_mul]
    ring
  have localSum (p : ℕ) (hp : p.Prime) :
      HasSum (fun k : ℕ => f (p^k)) (1+a p/((p:ℝ)-1)) := by
    let r := (p:ℝ)⁻¹
    have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hpos : (0:ℝ) < p := by linarith
    have hr : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ h1
    have g := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) hr).mul_left (a p*r)
    have eq (k : ℕ) : f (p^(k+1)) = (a p*r)*r^k := by
      simp only [f,Nat.primeFactors_pow_succ,hp.primeFactors,Finset.prod_singleton,Nat.cast_pow]
      simp [r,pow_succ,div_eq_mul_inv,mul_comm,mul_assoc]
    have htail : HasSum (fun k : ℕ => f (p^(k+1))) (a p/((p:ℝ)-1)) := by
      convert g.congr_fun eq using 1
      dsimp [r]
      field_simp
    have hs := (hasSum_nat_add_iff (f := fun k : ℕ => f (p^k)) 1).mp htail
    simpa [unit,add_comm] using hs
  have absSum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p^k)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using (localSum p hp).summable
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    unit (fun h => mult h) (fun h => absSum h) X.primesLE).2
  let P := Nat.factoredNumbers X.primesLE
  let g (n : ℕ) := if n ∈ P then f n else 0
  have hsum : HasSum g (∏ p ∈ X.primesLE, (1+a p/((p:ℝ)-1))) := by
    apply (Subtype.val_injective.hasSum_iff (g := fun x : P => x.val) (f := g) ?_).mp
    · convert he using 1
      · funext n
        simp [g,n.prop]
      · rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesLE hp)]
        exact Finset.prod_congr rfl fun p hp => (localSum p (Nat.prime_of_mem_primesLE hp)).tsum_eq.symm
    · intro n hn
      have hn' : n ∉ P := fun h => hn ⟨⟨n,h⟩,rfl⟩
      simp [g,hn']
  have sub (n : ℕ) (hn : n ∈ Icc 1 X) : n ∈ P :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨Nat.ne_of_gt (mem_Icc.mp hn).1,fun p hp =>
      Nat.mem_primesLE.mpr (by
        have h := Nat.prime_of_mem_primeFactors hp
        have hle := (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hn).2
        tauto)⟩
  have bound := hsum.summable.sum_le_tsum (Icc 1 X) (fun n _ => show 0 ≤ g n by
    dsimp [g]; split_ifs; exact hf n; exact le_rfl)
  rw [hsum.tsum_eq] at bound
  exact (Finset.sum_congr rfl (fun n hn => (ite_eq_left (sub n hn)).symm) :
    (∑ n ∈ Icc 1 X, f n) = ∑ n ∈ Icc 1 X, g n).le.trans bound

end Band2500

namespace Band2500

open Real Finset

/-- Positive ordinate count, with multiplicities, for any subset below the cutoff. -/
theorem positive_count {T : ℝ} (hT : 1000 ≤ T) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)) ≤ 0.22*T*Real.log T := by
  have tp : 0 < T := by linarith
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  have hsub : S ⊆ Z := fun z hz => (hZ z).mpr (hs z hz)
  have hc := (abs_le.mp he).2
  push_cast at hc
  have l : 1 ≤ Real.log T := (Real.le_log_iff_exp_le tp).mpr (by linarith [Real.exp_one_lt_three])
  have lp : 0 ≤ Real.log T := by linarith
  have a : T/(2*Real.pi) ≤ T/6 := by
    apply div_le_div_of_nonneg_left tp.le (by norm_num)
    linarith [Real.pi_gt_three]
  have b : Real.log (T/(2*Real.pi*Real.exp 1)) ≤ Real.log T := by
    apply Real.log_le_log (by positivity)
    apply div_le_self tp.le
    nlinarith [Real.pi_gt_three,Real.add_one_le_exp 1,
      mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi-3)
        (by linarith [Real.add_one_le_exp 1] : 0 ≤ Real.exp 1-2)]
  have ab := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ T/(2*Real.pi))).trans
    (mul_le_mul_of_nonneg_right a lp)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  nlinarith only [hc,ab,l,mul_nonneg (sub_nonneg.mpr hT) lp]

noncomputable def eta (T : ℝ) : ℝ := 1/(6.36*(Real.log T-2.4))

theorem row_mass_of_moment {T d J : ℝ} (hT : 1000 ≤ T) (hd : 0 < d) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0)
    (hJ : (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)*max (z.re-(1-eta T-d)) 0) ≤ J) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))) ≤
      (0.22*T*Real.log T)*Real.exp (-2500*(eta T+d))+(Real.exp (-2500*eta T)/d)*J := by
  apply StageTwoBand.mass_of_horizontal_moment S _ _ (by norm_num : (0:ℝ) ≤ 2500)
    hd (fun _ _ => Nat.cast_nonneg _) _ _ hJ
  · intro z hz
    obtain ⟨h0,h1,hi,ht,hzeta⟩ := hs z hz
    have hp : 0 < z.im := by linarith
    have hg := high_gap h0 h1 hzeta (by rw [abs_of_pos hp]; exact hi.le)
    rw [abs_of_pos hp] at hg
    have hl : 2.4 < Real.log z.im := by
      apply (Real.lt_log_iff_exp_lt hp).mpr
      have h3 : Real.exp 3 < 27 := by
        rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (3:ℕ) ≠ 0)).trans_le (by norm_num)
      linarith [Real.exp_lt_exp.mpr (by norm_num : (2.4:ℝ)<3)]
    have he : eta T ≤ eta z.im := one_div_le_one_div_of_le (by linarith)
      (by linarith [Real.log_le_log hp ht])
    unfold eta at he
    unfold eta
    linarith
  · apply positive_count hT
    intro z hz
    obtain ⟨h0,h1,hi,ht,hzeta⟩ := hs z hz
    exact ⟨h0,h1,by linarith,ht,hzeta⟩

end Band2500

namespace Band2500

open Real Finset ArithmeticFunction

theorem jordan_squarefree (s : ℝ) {g : ℕ} (hg : Squarefree g) :
    jordan s g = ∏ p ∈ g.primeFactors, ((p:ℝ)^s-1) := by
  have f : (natPower s).IsMultiplicative := ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [natPower], fun {m n} hm hn _ => by
      simp [natPower,hm,hn,Real.mul_rpow]⟩
  have j : (jordan s).IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast.mul f
  rw [← j.prod_primeFactors hg]
  apply Finset.prod_congr rfl
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have eq := jordan_divisors s prime.pos
  rw [prime.divisors,Finset.sum_pair (Ne.symm prime.ne_one),j.map_one] at eq
  linarith

theorem taperedTerm_eq_mu {T X : ℝ} (hTX : T ≤ X) (b : ℝ) {d : Finset ℕ}
    (hd : ∀ p ∈ d, Nat.Prime p) :
    let m := ∏ p ∈ d, p
    taperedTerm ⌊T⌋₊ ⌊X⌋₊ b d =
      (ArithmeticFunction.moebius m:ℝ) *
        ((StageTwoBand.Row28.H (X/m)-StageTwoBand.Row28.H (T/m))/
        (StageTwoBand.Row28.H X-StageTwoBand.Row28.H T)) * (m:ℝ)^(-(1+b)) := by
  let m := ∏ p ∈ d, p
  have primes : m.primeFactors = d := Nat.primeFactors_prod hd
  have sf := Nat.squarefree_prod_primeFactors m
  rw [primes] at sf
  have mu := ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors sf
  change (∏ p ∈ m.primeFactors, ArithmeticFunction.moebius p) = _ at mu
  rw [primes] at mu
  have e : (ArithmeticFunction.moebius m:ℝ) = (-1:ℝ)^d.card := by
    have v : (∏ p ∈ d, ArithmeticFunction.moebius p) = ∏ _p ∈ d, (-1:ℤ) :=
      Finset.prod_congr rfl fun p hp => ArithmeticFunction.moebius_apply_prime (hd p hp)
    rw [Finset.prod_const] at v
    exact_mod_cast (mu.symm.trans v)
  dsimp only
  change taperedTerm ⌊T⌋₊ ⌊X⌋₊ b d = (ArithmeticFunction.moebius m:ℝ)*_*_
  rw [e]
  simp only [taperedTerm,StageTwoBand.Row28.H,Nat.floor_div_natCast,
    block_eq_harmonic (Nat.floor_mono hTX),
    block_eq_harmonic (Nat.div_le_div_right (Nat.floor_mono hTX))]

end Band2500

namespace Band2500

open Finset Real

private theorem sum_multiples (T X : ℕ) {m : ℕ} (hm : 0 < m) (F : ℕ → ℝ) :
    (∑ k ∈ Ioc T X, if m ∣ k then F k else 0) =
      ∑ j ∈ Ioc (T/m) (X/m), F (m*j) := by
  rw [← Finset.sum_filter,eq_comm]
  apply Finset.sum_nbij' (m*·) (·/m)
  · intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hm).mp hl,
       by simpa [mul_comm] using (Nat.le_div_iff_mul_le hm).mp hr⟩,dvd_mul_right ..⟩
  · intro k hk
    obtain ⟨hk,hdiv⟩ := Finset.mem_filter.mp hk
    have e := Nat.div_mul_cancel hdiv
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by rw [e]; exact (mem_Ioc.mp hk).1),
      (Nat.le_div_iff_mul_le hm).mpr (by rw [e]; exact (mem_Ioc.mp hk).2)⟩
  · intro j _
    exact Nat.mul_div_cancel_left j hm
  · intro k hk
    rw [mul_comm,Nat.div_mul_cancel (mem_filter.mp hk).2]
  · intros
    rfl

noncomputable def harmonicY (T X : ℕ) (b : ℝ) (g : Finset ℕ) : ℝ :=
  ∑ d ∈ X.primesLE.powerset, if g ⊆ d then taperedTerm T X b d else 0

/-- After taking absolute values the transform is a positive harmonic sum over multiples. -/
theorem harmonicY_abs {T X : ℕ} (hTX : T < X) {b : ℝ} (hb : 0 ≤ b)
    {g : Finset ℕ} (hg : g ⊆ X.primesLE) :
    |harmonicY T X b g| =
      (∏ p ∈ g, (p:ℝ)^(-b))/block T X *
        ∑ k ∈ Ioc T X, if (∏ p ∈ g,p) ∣ k then
          (∏ p ∈ k.primeFactors, if p ∈ g then 1 else 1-(p:ℝ)^(-b))/(k:ℝ) else 0 := by
  classical
  let P := X.primesLE
  let m := ∏ p ∈ g,p
  let a (p : ℕ) : ℝ := if p ∈ g then 1 else 1-(p:ℝ)^(-b)
  have ha (p : ℕ) (hp : p.Prime) : 0 ≤ a p := by
    dsimp [a]; split_ifs
    · exact zero_le_one
    · exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hp.one_le) (neg_nonpos.mpr hb))
  have hD : 0 < block T X := Finset.sum_pos
    (fun k hk => inv_pos.mpr (by exact_mod_cast (Nat.zero_le T).trans_lt (mem_Ioc.mp hk).1))
    ⟨X,mem_Ioc.mpr ⟨hTX,le_rfl⟩⟩
  have e : harmonicY T X b g =
      (-1:ℝ)^g.card * ∑ k ∈ Ioc T X, ((k:ℝ)⁻¹/block T X) *
        ((∏ p ∈ g, primeMask b k p)*∏ p ∈ P \ g, (1-primeMask b k p)) := by
    rw [← mixture_transform hg]
    exact Finset.sum_congr rfl fun d hd => by
      rw [taperedTerm_mixture (fun p hp => Nat.prime_of_mem_primesLE (mem_powerset.mp hd hp))]
  have term (k : ℕ) (hk : k ∈ Ioc T X) :
      (∏ p ∈ g, primeMask b k p)*(∏ p ∈ P \ g, (1-primeMask b k p)) =
        if m ∣ k then (∏ p ∈ g, (p:ℝ)^(-b))*∏ p ∈ k.primeFactors,a p else 0 := by
    have kp : 0 < k := (Nat.zero_le T).trans_lt (mem_Ioc.mp hk).1
    have sk : k.primeFactors ⊆ P := fun p hp => Nat.mem_primesLE.mpr (by
      have h := Nat.prime_of_mem_primeFactors hp
      have hle := (Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hk).2
      tauto)
    by_cases hm : m ∣ k
    · rw [ite_eq_left hm]
      congr 1
      · exact Finset.prod_congr rfl fun p hp =>
          ite_eq_left ((Finset.dvd_prod_of_mem (fun i : ℕ => i) hp).trans hm)
      · let v (p : ℕ) : ℝ := if p ∣ k then a p else 1
        have h1 : (∏ p ∈ P \ g, (1-primeMask b k p)) = ∏ p ∈ P, v p := by
          rw [← Finset.prod_sdiff hg (f := v)]
          have u : (∏ p ∈ g, v p) = 1 := Finset.prod_eq_one fun p hp => by simp [v,a,hp]
          rw [u,mul_one]
          apply Finset.prod_congr rfl
          intro p hp
          by_cases h : p ∣ k <;> simp [v,a,primeMask,h,(mem_sdiff.mp hp).2]
        rw [h1,← Finset.prod_subset sk (f := v)]
        · apply Finset.prod_congr rfl
          intro p hp
          simp [v,Nat.dvd_of_mem_primeFactors hp]
        · intro p hp hn
          have hn' : ¬p ∣ k := fun hd => hn ((Nat.prime_of_mem_primesLE hp).mem_primeFactors hd kp.ne')
          simp [v,hn']
    · have ex : ∃ p ∈ g, ¬p ∣ k := by
        by_contra! hall
        exact hm (Finset.prod_primes_dvd k (fun p hp => (Nat.prime_of_mem_primesLE (hg hp)).prime) hall)
      obtain ⟨p,hp,hn⟩ := ex
      rw [ite_eq_right hm,Finset.prod_eq_zero hp (by simp [primeMask,hn]),zero_mul]
  rw [e,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul]
  rw [Finset.sum_congr (s₁ := Ioc T X) rfl fun (k : ℕ) hk => congrArg (((k:ℝ)⁻¹/block T X)*·) (term k hk)]
  rw [abs_of_nonneg,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k _
    change _ * (if m ∣ k then _ else _) = _ * (if m ∣ k then _ else _)
    split_ifs <;> (try dsimp only [a]) <;> ring
  · apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (by positivity)
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun p hp => ha p (Nat.prime_of_mem_primeFactors hp))
    · exact le_rfl

end Band2500

namespace Band2500

open Finset Real

/-- Uniform diagonal bound for the uncorrected harmonic coefficients. -/
theorem harmonicY_max {T X : ℕ} (hTX : T < X) {b : ℝ} (hb : 0 ≤ b)
    {g : Finset ℕ} (hg : g ⊆ X.primesLE) :
    jordan (1+b) (∏ p ∈ g,p)*|harmonicY T X b g| ≤
      Real.exp (b*(Real.log X+9))/block T X := by
  classical
  let m := ∏ p ∈ g,p
  let a (p : ℕ) : ℝ := if p ∈ g then 1 else 1-(p:ℝ)^(-b)
  let f (j : ℕ) := (∏ p ∈ j.primeFactors,a p)/(j:ℝ)
  let r (p : ℕ) : ℝ := 1+(1-(p:ℝ)^(-b))/((p:ℝ)-1)
  have hp (p : ℕ) (h : p ∈ g) := Nat.prime_of_mem_primesLE (hg h)
  have hm : 0 < m := Finset.prod_pos fun p h => (hp p h).pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ha (p : ℕ) (h : Nat.Prime p) : 0 ≤ a p := by
    dsimp [a]
    split_ifs
    · exact zero_le_one
    · exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast h.one_le) (neg_nonpos.mpr hb))
  have pm : m.primeFactors = g := Nat.primeFactors_prod hp
  have fact (j : ℕ) (hj : 0 < j) : f (m*j) = (m:ℝ)⁻¹*f j := by
    have e := Finset.prod_subset (Finset.subset_union_right (s₁ := g) (s₂ := j.primeFactors)) (f := a)
      (fun p h hn => show a p = 1 from ite_eq_left ((Finset.mem_union.mp h).resolve_right hn))
    dsimp only [f]
    rw [Nat.primeFactors_mul hm.ne' hj.ne',pm,← e,Nat.cast_mul]
    ring
  have major : (∑ k ∈ Ioc T X, if m ∣ k then f k else 0) ≤
      (m:ℝ)⁻¹*∏ p ∈ X.primesLE,(1+a p/((p:ℝ)-1)) := by
    rw [sum_multiples T X hm,Finset.sum_congr rfl fun j hj =>
      fact j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1),← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm'.le)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (s := Ioc (T/m) (X/m)) (t := Icc 1 X)
      (fun j hj => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1,
        (mem_Ioc.mp hj).2.trans (Nat.div_le_self _ _)⟩) ?_).trans (smooth_harmonic_bound X a ha)
    intro j _ _
    exact div_nonneg (Finset.prod_nonneg fun p h => ha p (Nat.prime_of_mem_primeFactors h)) (Nat.cast_nonneg _)
  have sf := Nat.squarefree_prod_primeFactors m
  rw [pm] at sf
  have diag := jordan_squarefree (1+b) sf
  change jordan (1+b) m = _ at diag
  rw [pm] at diag
  let c (p : ℕ) := ((p:ℝ)^(1+b)-1)*(p:ℝ)^(-b)/(p:ℝ)
  have hc (p : ℕ) (h : p ∈ g) : 0 ≤ (p:ℝ)^(1+b)-1 :=
    sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast (hp p h).one_le) (by linarith))
  have scalar (p : ℕ) (h : p ∈ g) : c p*(1+a p/((p:ℝ)-1)) = r p := by
    have pone : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    have pp : (0:ℝ) < p := by linarith
    have e : (p:ℝ)^(1+b)*(p:ℝ)^(-b) = (p:ℝ) := by
      rw [← Real.rpow_add pp,show 1+b+-b = 1 by ring,Real.rpow_one]
    dsimp [c,r,a]
    rw [ite_eq_left h]
    field_simp [ne_of_gt pp,sub_ne_zero.mpr (ne_of_gt pone)]
    linear_combination ((p:ℝ)-1+1)*e
  have product : (∏ p ∈ g,c p)*(∏ p ∈ X.primesLE,(1+a p/((p:ℝ)-1))) =
      ∏ p ∈ X.primesLE,r p := by
    rw [← Finset.prod_sdiff hg (f := r),
      ← Finset.prod_sdiff hg (f := fun p => 1+a p/((p:ℝ)-1))]
    rw [mul_left_comm,← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun p h => by simp [a,r,(mem_sdiff.mp h).2]
    · exact Finset.prod_congr rfl scalar
  have hd : 0 < block T X := Finset.sum_pos
    (fun k hk => inv_pos.mpr (by exact_mod_cast (Nat.zero_le T).trans_lt (mem_Ioc.mp hk).1))
    ⟨X,mem_Ioc.mpr ⟨hTX,le_rfl⟩⟩
  rw [harmonicY_abs hTX hb hg,← mul_assoc,le_div_iff₀ hd]
  change jordan (1+b) m * ((∏ p ∈ g,(p:ℝ)^(-b))/block T X) *
    (∑ k ∈ Ioc T X, if m ∣ k then f k else 0)*block T X ≤ _
  rw [diag]
  let t := ∏ p ∈ g,((p:ℝ)^(1+b)-1)
  let q := ∏ p ∈ g,(p:ℝ)^(-b)
  change t*(q/block T X)*_*block T X ≤ _
  rw [show ∀ v : ℝ, t*(q/block T X)*v*block T X = t*q*v by intro v; field_simp]
  have tq : 0 ≤ t*q := mul_nonneg (Finset.prod_nonneg hc) (Finset.prod_nonneg fun _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left major tq).trans ?_
  rw [← mul_assoc,show t*q*(m:ℝ)⁻¹ = ∏ p ∈ g,c p by
    simp only [t,q,m,c,Nat.cast_prod,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]]
  rw [product]
  exact euler_ratio_bound X ((Nat.zero_le T).trans_lt hTX) hb

end Band2500

namespace Band2500

open Finset Real

theorem harmonic_diagonal_bound {T X : ℕ} (hTX : T < X) {b : ℝ} (hb : 0 ≤ b) :
    (∑ g ∈ X.primesLE.powerset, jordan (1+b) (∏ p ∈ g,p)*(harmonicY T X b g)^2) ≤
      Real.exp (b*(Real.log X+9))/block T X := by
  let C := Real.exp (b*(Real.log X+9))/block T X
  calc
    _ ≤ ∑ g ∈ X.primesLE.powerset, C*|harmonicY T X b g| := by
      apply Finset.sum_le_sum
      intro g hg
      have h := mul_le_mul_of_nonneg_right (harmonicY_max hTX hb (mem_powerset.mp hg))
        (abs_nonneg (harmonicY T X b g))
      rwa [mul_assoc,← sq,sq_abs] at h
    _ = C := by rw [← Finset.mul_sum,show (∑ g ∈ X.primesLE.powerset, |harmonicY T X b g|) = 1 from harmonic_norm hTX hb,mul_one]

theorem square_sum_triangle {ι : Type*} (I : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ I,(u i+v i)^2) ≤
      (Real.sqrt (∑ i ∈ I,(u i)^2) + Real.sqrt (∑ i ∈ I,(v i)^2))^2 := by
  have hu : 0 ≤ ∑ i ∈ I,(u i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ I,(v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hex : (∑ i ∈ I,(u i+v i)^2) =
      (∑ i ∈ I,(u i)^2)+2*(∑ i ∈ I,u i*v i)+(∑ i ∈ I,(v i)^2) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hex]
  nlinarith only [Real.sum_mul_le_sqrt_mul_sqrt I u v,Real.sq_sqrt hu,Real.sq_sqrt hv]

end Band2500

namespace Band2500

open Finset Real

private theorem mask_squarefree {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P,p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P,p)
  rwa [Nat.primeFactors_prod hp] at h

theorem squarefree_sum (X : ℕ) (f : ℕ → ℝ) (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hl : ∀ n, X < n → f n = 0) :
    (∑ n ∈ Icc 1 X, f n) = ∑ d ∈ X.primesLE.powerset, f (∏ p ∈ d,p) := by
  classical
  let m (d : Finset ℕ) := ∏ p ∈ d,p
  have e : (∑ n ∈ (Icc 1 X).filter Squarefree, f n) =
      ∑ d ∈ X.primesLE.powerset.filter (fun d => m d ≤ X), f (m d) := by
    apply Finset.sum_nbij' Nat.primeFactors m
    · intro n hn
      obtain ⟨hi,hf⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_powerset.mpr (fun p hp => ?_),?_⟩
      · have h := Nat.prime_of_mem_primeFactors hp
        have l := (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hi).2
        exact Nat.mem_primesLE.mpr (by tauto)
      · simpa [m,Nat.prod_primeFactors_of_squarefree hf] using (mem_Icc.mp hi).2
    · intro d hd
      obtain ⟨hs,hx⟩ := mem_filter.mp hd
      have p (i : ℕ) (hi : i ∈ d) := Nat.prime_of_mem_primesLE (mem_powerset.mp hs hi)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Finset.prod_pos (fun i hi => (p i hi).pos),hx⟩,mask_squarefree p⟩
    · intro n hn
      exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2
    · intro d hd
      exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (mem_powerset.mp (mem_filter.mp hd).1 hp)
    · intro n hn
      rw [show m n.primeFactors = n from Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2]
  rw [Finset.sum_filter,Finset.sum_filter] at e
  convert e using 1
  · exact Finset.sum_congr rfl fun n _ => by by_cases h : Squarefree n <;> simp [h,hs]
  · exact Finset.sum_congr rfl fun d _ => by
      change f (m d) = _
      by_cases h : m d ≤ X
      · simp [h]
      · simp [h,hl _ (lt_of_not_ge h)]

noncomputable def rawWeight (T X n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n:ℝ)*(block (T/n) (X/n)/block T X)

private theorem rawWeight_nonsq (T X n : ℕ) (h : ¬Squarefree n) : rawWeight T X n = 0 := by
  simp [rawWeight,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private theorem rawWeight_above {T X n : ℕ} (hTX : T ≤ X) (hn : X < n) : rawWeight T X n = 0 := by
  simp [rawWeight,block,Nat.div_eq_of_lt hn,Nat.div_eq_of_lt (hTX.trans_lt hn)]

theorem divisor_transform {T X : ℕ} (hTX : T ≤ X) (b : ℝ) {g : Finset ℕ} (hg : g ⊆ X.primesLE) :
    (∑ i ∈ Icc 1 X, if (∏ p ∈ g,p) ∣ i then rawWeight T X i*(i:ℝ)^(-(1+b)) else 0) =
      harmonicY T X b g := by
  rw [squarefree_sum X _ (fun i h => by simp [rawWeight_nonsq T X i h])
    (fun i h => by simp [rawWeight_above hTX h])]
  apply Finset.sum_congr rfl
  intro d hd
  have pd (p : ℕ) (hp : p ∈ d) := Nat.prime_of_mem_primesLE (mem_powerset.mp hd hp)
  have pg (p : ℕ) (hp : p ∈ g) := Nat.prime_of_mem_primesLE (hg hp)
  let m := ∏ p ∈ d,p
  let k := ∏ p ∈ g,p
  have mp : m.primeFactors = d := Nat.primeFactors_prod pd
  have kp : k.primeFactors = g := Nat.primeFactors_prod pg
  have md : 0 < m := Finset.prod_pos fun p h => (pd p h).pos
  have ek : (∏ p ∈ k.primeFactors,p) = k := by rw [kp]
  have iff : k ∣ m ↔ g ⊆ d := by
    simpa only [ek,kp,mp] using (Nat.prod_primeFactors_dvd_iff (n := k) md.ne')
  change (if k ∣ m then _ else 0) = (if g ⊆ d then _ else 0)
  simp only [iff]
  split_ifs
  · have mul := ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors (mask_squarefree pd)
    change (∏ p ∈ m.primeFactors, ArithmeticFunction.moebius p) = ArithmeticFunction.moebius m at mul
    rw [mp,Finset.prod_congr rfl (fun p hp => ArithmeticFunction.moebius_apply_prime (pd p hp)),Finset.prod_const] at mul
    have e : (ArithmeticFunction.moebius m:ℝ) = (-1:ℝ)^d.card := by exact_mod_cast mul.symm
    change (ArithmeticFunction.moebius m:ℝ)*_*_ = _
    rw [e]
    rfl
  · rfl

theorem raw_dirichlet_bound {T X : ℕ} (hTX : T < X) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n:ℝ)^(-(1+b))*(∑ i ∈ Icc 1 X, if i ∣ n then rawWeight T X i else 0)^2) ≤
      (∑' n : ℕ, (n:ℝ)^(-(1+b)))*(Real.exp (b*(Real.log X+9))/block T X) := by
  let y (g : ℕ) := ∑ i ∈ Icc 1 X, if g ∣ i then rawWeight T X i*(i:ℝ)^(-(1+b)) else 0
  have nonsq (g : ℕ) (hg : ¬Squarefree g) : y g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rw [rawWeight_nonsq _ _ _ fun h => hg (h.squarefree_of_dvd hi),zero_mul]
    · rfl
  have above (g : ℕ) (hg : X < g) : y g = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right fun h => hg.not_ge ((Nat.le_of_dvd (mem_Icc.mp hi).1 h).trans (mem_Icc.mp hi).2)
  have diag : (∑ g ∈ Icc 1 X,jordan (1+b) g*(y g)^2) ≤ Real.exp (b*(Real.log X+9))/block T X := by
    rw [squarefree_sum X _ (fun g h => by simp [nonsq g h]) (fun g h => by simp [above g h])]
    refine (Finset.sum_congr rfl (fun g hg => ?_)).le.trans (harmonic_diagonal_bound hTX hb.le)
    rw [show y (∏ p ∈ g,p) = harmonicY T X b g from divisor_transform hTX.le b (mem_powerset.mp hg)]
  have h := selberg_moment X (rawWeight T X) (show 1 < 1+b by linarith)
  have bound := h.summable.sum_le_tsum (Icc 1 N) fun n _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _)
  rw [h.tsum_eq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left diag (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _))

end Band2500

namespace Band2500

open Finset Real

/-- A short perturbation of size c times its divisor costs at most zeta times c² Q² H(Q). -/
theorem correction_moment {c s : ℝ} (hc : 0 ≤ c) (hs : 1 < s) (Q N : ℕ) (v : ℕ → ℝ)
    (hv : ∀ d ∈ Icc 1 Q, |v d| ≤ c*d) :
    (∑ n ∈ Icc 1 N,(n:ℝ)^(-s)*(∑ d ∈ Icc 1 Q, if d ∣ n then v d else 0)^2) ≤
      (∑' n : ℕ,(n:ℝ)^(-s))*((c*Q)^2*(harmonic Q:ℝ)) := by
  let D := Icc 1 Q
  have pos (i : ℕ) (hi : i ∈ D) : 0 < i := (mem_Icc.mp hi).1
  have point (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ D) :
      v i*v j*((i.lcm j:ℕ):ℝ)^(-s) ≤ c^2*(i.gcd j) := by
    let l := i.lcm j
    have lp : (0:ℝ) < l := by exact_mod_cast Nat.lcm_pos (pos i hi) (pos j hj)
    have l1 : (1:ℝ) ≤ l := by exact_mod_cast Nat.lcm_pos (pos i hi) (pos j hj)
    have hpow : (l:ℝ)^(-s) ≤ (l:ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le l1 (by linarith)
    have ij := mul_le_mul (hv i hi) (hv j hj) (abs_nonneg _) (mul_nonneg hc (Nat.cast_nonneg _))
    rw [← abs_mul] at ij
    have e : ((i.gcd j:ℕ):ℝ)*l = (i:ℝ)*j := by exact_mod_cast Nat.gcd_mul_lcm i j
    calc _ ≤ (c*i*(c*j))*(l:ℝ)⁻¹ := mul_le_mul ((le_abs_self _).trans ij) hpow
            (Real.rpow_nonneg lp.le _) (by positivity)
         _ = _ := by field_simp; linear_combination -c^2*e
  have gcd_sum (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ D) :
      (i.gcd j:ℝ) ≤ ∑ g ∈ D, if g ∣ i ∧ g ∣ j then (g:ℝ) else 0 := by
    have mem : i.gcd j ∈ D := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left j (pos i hi),
      (Nat.gcd_le_left j (pos i hi)).trans (mem_Icc.mp hi).2⟩
    have h := Finset.single_le_sum (f := fun g : ℕ => if g ∣ i ∧ g ∣ j then (g:ℝ) else 0)
      (fun g _ => by split_ifs <;> positivity) mem
    simpa only [Nat.gcd_dvd_left,Nat.gcd_dvd_right,and_self,ite_true] using h
  have counts (g : ℕ) : (∑ i ∈ D, if g ∣ i then (1:ℝ) else 0) = (Q/g:ℕ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    change ((#((Icc 1 Q).filter (fun i => g ∣ i)):ℕ):ℝ) = _
    rw [show Icc 1 Q = Ioc 0 Q by rfl,Nat.Ioc_filter_dvd_card_eq_div]
  have per (g : ℕ) (hg : g ∈ D) : (g:ℝ)*((Q/g:ℕ):ℝ)^2 ≤ (Q:ℝ)^2*(g:ℝ)⁻¹ := by
    have gp : 0 < (g:ℝ) := by exact_mod_cast pos g hg
    have h : (g:ℝ)*((Q/g:ℕ):ℝ) ≤ Q := by exact_mod_cast Nat.mul_div_le Q g
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    field_simp
    nlinarith only [h2]
  have total : (∑ i ∈ D,∑ j ∈ D, (i.gcd j:ℝ)) ≤ (Q:ℝ)^2*(harmonic Q:ℝ) := by
    refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (gcd_sum i hi)).trans ?_
    have e := divisor_diagonal D D (fun _ => 1) (fun g => (g:ℝ))
    simp only [mul_one] at e
    rw [e]
    simp_rw [counts]
    refine (Finset.sum_le_sum per).trans_eq ?_
    rw [← Finset.mul_sum,harmonic_eq_sum_Icc]
    push_cast
    rfl
  have h := lcm_moment D v pos hs
  have part := h.summable.sum_le_tsum (Icc 1 N) fun n _ => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _)
  rw [h.tsum_eq] at part
  refine part.trans (mul_le_mul_of_nonneg_left ?_ (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _))
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (point i hi)).trans ?_
  simp_rw [← Finset.mul_sum]
  calc _ ≤ c^2*((Q:ℝ)^2*(harmonic Q:ℝ)) := mul_le_mul_of_nonneg_left total (sq_nonneg _)
       _ = _ := by ring

end Band2500

namespace Band2500

open Real Finset
open StageTwoBand.Row28 (H)

theorem harmonic_block_error {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) :
    |H v-H a-Real.log (v/a)| ≤ 1/a := by
  let m := ⌊a⌋₊
  let n := ⌊v⌋₊
  have hv := lt_of_lt_of_le ha hav
  have mn : m ≤ n := Nat.floor_mono hav
  have mlo : (m:ℝ) ≤ a := Nat.floor_le ha.le
  have mhi : a < (m:ℝ)+1 := Nat.lt_floor_add_one a
  have nlo : (n:ℝ) ≤ v := Nat.floor_le hv.le
  have nhi : v < (n:ℝ)+1 := Nat.lt_floor_add_one v
  have mp : 0 < (m:ℝ)+1 := by positivity
  have l1 := Real.strictMono_eulerMascheroniSeq.monotone mn
  change (harmonic m:ℝ)-Real.log ((m:ℝ)+1) ≤ (harmonic n:ℝ)-Real.log ((n:ℝ)+1) at l1
  have e := Real.log_le_sub_one_of_pos (div_pos mp ha)
  rw [Real.log_div mp.ne' ha.ne'] at e
  have e' : ((m:ℝ)+1)/a-1 ≤ 1/a := by field_simp; linarith
  change |(harmonic n:ℝ)-(harmonic m:ℝ)-Real.log (v/a)| ≤ 1/a
  rw [Real.log_div hv.ne' ha.ne',abs_le]
  constructor
  · linarith [Real.log_le_log hv nhi.le]
  · by_cases eq : m = n
    · rw [eq,sub_self]
      linarith [Real.log_le_log ha hav,one_div_pos.mpr ha]
    · have hmn : m+1 ≤ n := by omega
      have np : 0 < n := by omega
      have l2 := Real.strictAnti_eulerMascheroniSeq'.antitone hmn
      simp only [Real.eulerMascheroniSeq',Nat.succ_ne_zero,np.ne',ite_false,harmonic_succ,
        Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one,Rat.cast_one] at l2
      have hnn : (0:ℝ) < n := by exact_mod_cast np
      have hi := one_div_le_one_div_of_le ha mhi.le
      rw [one_div] at hi
      linarith [Real.log_le_log hnn nlo,Real.log_le_log ha mhi.le]

theorem rawWeight_error {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X)
    (hD : 0 < H X-H T) {d : ℕ} (hd : 0 < d) :
    |rawWeight ⌊T⌋₊ ⌊X⌋₊ d-(ArithmeticFunction.moebius d:ℝ)| ≤
      ((d:ℝ)+1)/(T*(H X-H T)) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have xp := lt_of_lt_of_le hT hTX
  have h1 := abs_le.mp (harmonic_block_error (div_pos hT dp) (div_le_div_of_nonneg_right hTX dp.le))
  have h2 := abs_le.mp (harmonic_block_error hT hTX)
  rw [show X/d/(T/d) = X/T by field_simp,one_div_div] at h1
  let D := H X-H T
  let B := H (X/d)-H (T/d)
  have den : 0 < D := hD
  have herr : |B-D| ≤ ((d:ℝ)+1)/T := by
    rw [add_div,abs_le]
    dsimp only [B,D]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hB : block (⌊T⌋₊/d) (⌊X⌋₊/d) = B := by
    simp [B,H,Nat.floor_div_natCast,block_eq_harmonic (Nat.div_le_div_right (Nat.floor_mono hTX))]
  have hden : block ⌊T⌋₊ ⌊X⌋₊ = D := block_eq_harmonic (Nat.floor_mono hTX)
  rw [rawWeight,hB,hden,show (ArithmeticFunction.moebius d:ℝ)*(B/D)-(ArithmeticFunction.moebius d:ℝ) =
    (ArithmeticFunction.moebius d:ℝ)*((B-D)/D) by field_simp]
  rw [abs_mul,abs_div,abs_of_pos den]
  have mu : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc _ ≤ 1*(((d:ℝ)+1)/T/D) := mul_le_mul mu (div_le_div_of_nonneg_right herr den.le) (by positivity) zero_le_one
       _ = _ := by rw [one_mul,div_div]

end Band2500

namespace Band2500

open Real Finset
open StageTwoBand.Row28 (H)
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds

private theorem zeta_factor {b : ℝ} (hb : 0 < b) :
    (∑' n : ℕ,(n:ℝ)^(-(1+b))) ≤ 1+1/b := by
  rw [← CenterNumerics.norm_zeta_eq_tsum_rpow (show 1 < 1+b by linarith)]
  simpa using BacklundLowRange.norm_zeta_le_one_add_inv (s := ((1+b:ℝ):ℂ)) (by simpa)

noncomputable def divisorSum (X : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 X, if d ∣ n then w d else 0

noncomputable def harmonicCoeff (T X : ℝ) (Q n : ℕ) : ℝ :=
  divisorSum ⌊X⌋₊ (rawWeight ⌊T⌋₊ ⌊X⌋₊) n +
  divisorSum Q (fun d => (ArithmeticFunction.moebius d:ℝ)-rawWeight ⌊T⌋₊ ⌊X⌋₊ d) n

theorem harmonicCoeff_eq {T X : ℝ} {Q : ℕ} (hQ : Q ≤ ⌊X⌋₊) (n : ℕ) :
    harmonicCoeff T X Q n = divisorSum ⌊X⌋₊
      (fun d => if d ≤ Q then (ArithmeticFunction.moebius d:ℝ) else rawWeight ⌊T⌋₊ ⌊X⌋₊ d) n := by
  let u := rawWeight ⌊T⌋₊ ⌊X⌋₊
  let f (d : ℕ) := if d ∣ n then (ArithmeticFunction.moebius d:ℝ)-u d else 0
  have e : (∑ d ∈ Icc 1 Q,f d) = ∑ d ∈ Icc 1 ⌊X⌋₊,if d ≤ Q then f d else 0 := by
    have sets : (Icc 1 ⌊X⌋₊).filter (fun d => d ≤ Q) = Icc 1 Q := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [← sets,Finset.sum_filter]
  change (∑ d ∈ Icc 1 ⌊X⌋₊,if d ∣ n then u d else 0)+(∑ d ∈ Icc 1 Q,f d) = _
  rw [e,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    by_cases hd : d ≤ Q <;> by_cases hn : d ∣ n <;> simp [hd,hn,f,u]

/-- Long moment of the actual low-corrected harmonic mollifier at general cutoffs. -/
theorem long_moment {T X b : ℝ} (hT : 0 < T) (hTX : T ≤ X) (hfloor : ⌊T⌋₊ < ⌊X⌋₊)
    (hb : 0 < b) (Q N : ℕ) (hN : 1 ≤ N) :
    let D := H X-H T
    let U := (1+1/b)*Real.exp (b*(Real.log X+9))/D-1
    let E2 := (1+1/b)*(2*Q/(T*D))^2*(harmonic Q:ℝ)
    (∑ n ∈ Icc 2 N,(n:ℝ)^(-(1+b))*(harmonicCoeff T X Q n)^2) ≤
      (Real.sqrt U+Real.sqrt E2)^2 := by
  let D := H X-H T
  let K := 1+1/b
  let Z := ∑' n : ℕ,(n:ℝ)^(-(1+b))
  let u := rawWeight ⌊T⌋₊ ⌊X⌋₊
  let v (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)-u d
  let F := divisorSum ⌊X⌋₊ u
  let G := divisorSum Q v
  let A := Icc 2 N
  let t (n : ℕ) := (n:ℝ)^(-(1+b))
  have ht (n : ℕ) : 0 ≤ t n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have bD : block ⌊T⌋₊ ⌊X⌋₊ = D := block_eq_harmonic (Nat.floor_mono hTX)
  have dp : 0 < D := bD ▸ Finset.sum_pos
    (fun k (hk : k ∈ Ioc ⌊T⌋₊ ⌊X⌋₊) => inv_pos.mpr
      (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1))
    ⟨⌊X⌋₊,mem_Ioc.mpr ⟨hfloor,le_rfl⟩⟩
  have zp : 0 ≤ Z := tsum_nonneg ht
  have zk : Z ≤ K := zeta_factor hb
  have xfloor : (0:ℝ) < ⌊X⌋₊ := by exact_mod_cast (Nat.zero_le _).trans_lt hfloor
  have logle := Real.log_le_log xfloor (Nat.floor_le (hT.trans_le hTX).le)
  have one : F 1 = 1 := by
    have mem : 1 ∈ Icc 1 ⌊X⌋₊ := mem_Icc.mpr ⟨le_rfl,(Nat.zero_le _).trans_lt hfloor⟩
    simp [F,divisorSum,Nat.dvd_one,u,rawWeight,mem,bD,dp.ne']
  have bf : (∑ n ∈ A,t n*(F n)^2) ≤ K*Real.exp (b*(Real.log X+9))/D-1 := by
    have h := raw_dirichlet_bound hfloor hb N
    change (∑ n ∈ Icc 1 N,t n*(F n)^2) ≤ Z*(_/block ⌊T⌋₊ ⌊X⌋₊) at h
    have sets : Icc 1 N = insert 1 (Icc 2 N) := by ext n; simp only [mem_insert,mem_Icc]; omega
    rw [sets,Finset.sum_insert (by simp : 1 ∉ Icc 2 N),one,bD] at h
    have t1 : t 1 = 1 := by simp [t]
    rw [t1] at h
    have he : Real.exp (b*(Real.log (⌊X⌋₊:ℝ)+9)) ≤ Real.exp (b*(Real.log X+9)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hb.le)
    have hx := mul_le_mul zk (div_le_div_of_nonneg_right he dp.le)
      (div_nonneg (Real.exp_pos _).le dp.le) (zp.trans zk)
    dsimp only [A]
    rw [mul_div_assoc]
    linarith
  let c := 2/(T*D)
  have hv (d : ℕ) (hd : d ∈ Icc 1 Q) : |v d| ≤ c*d := by
    have p : 0 < d := (mem_Icc.mp hd).1
    have p' : (1:ℝ) ≤ d := by exact_mod_cast p
    rw [show |v d| = |u d-(ArithmeticFunction.moebius d:ℝ)| from abs_sub_comm ..]
    refine (rawWeight_error hT hTX dp p).trans ?_
    change ((d:ℝ)+1)/(T*D) ≤ 2/(T*D)*d
    field_simp
    linarith
  have bg : (∑ n ∈ A,t n*(G n)^2) ≤ K*(2*Q/(T*D))^2*(harmonic Q:ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 N)
      (fun n hn => mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,(mem_Icc.mp hn).2⟩)
      (fun n _ _ => mul_nonneg (ht n) (sq_nonneg _))).trans ?_
    have h := correction_moment (c := c) (by dsimp [c]; positivity) (show 1 < 1+b by linarith) Q N v hv
    have hq : 0 ≤ (harmonic Q:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; positivity
    have zle := mul_le_mul_of_nonneg_right zk (mul_nonneg (sq_nonneg (c*Q)) hq)
    refine h.trans (zle.trans_eq ?_)
    dsimp [c]; ring
  let ff (n : ℕ) := Real.sqrt (t n)*F n
  let gg (n : ℕ) := Real.sqrt (t n)*G n
  have ef (n : ℕ) : (ff n)^2 = t n*(F n)^2 := by simp [ff,mul_pow,Real.sq_sqrt (ht n)]
  have eg (n : ℕ) : (gg n)^2 = t n*(G n)^2 := by simp [gg,mul_pow,Real.sq_sqrt (ht n)]
  have efg (n : ℕ) : (ff n+gg n)^2 = t n*(harmonicCoeff T X Q n)^2 := by
    change (Real.sqrt (t n)*F n+Real.sqrt (t n)*G n)^2 = t n*(F n+G n)^2
    rw [← mul_add,mul_pow,Real.sq_sqrt (ht n)]
  have tri := square_sum_triangle A ff gg
  simp_rw [efg,ef,eg] at tri
  exact tri.trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (Real.sqrt_le_sqrt bf) (Real.sqrt_le_sqrt bg)) 2)

end Band2500

namespace Band2500

open Real Finset
open StageTwoBand.Row28 (H smallDivSum smallDiv_square_mean)

private theorem divisorSum_eq {X n : ℕ} (hn : 0 < n) (hX : n ≤ X) (w : ℕ → ℝ) :
    divisorSum X w n = ∑ d ∈ n.divisors, w d := by
  rw [divisorSum,← Finset.sum_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2,hn.ne'⟩
  · rintro ⟨hd,_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans hX⟩,hd⟩

theorem short_coeff {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hX : (T:ℝ) ≤ X)
    (hd : 0 < H X-H T) {n : ℕ} (hn : 2 ≤ n) (hnt : n ≤ T) :
    |harmonicCoeff T X (T/100) n| ≤
      1.01*n/((T:ℝ)*(H X-H T))*smallDivSum n := by
  let D := H X-H T
  let u := rawWeight ⌊(T:ℝ)⌋₊ ⌊X⌋₊
  let w (d : ℕ) : ℝ := if d ≤ T/100 then (ArithmeticFunction.moebius d:ℝ) else u d
  let v (d : ℕ) := w d-(ArithmeticFunction.moebius d:ℝ)
  let F := (Icc 1 100).filter (fun k => k ∣ n)
  have hn0 : 0 < n := by omega
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have dp : 0 < D := hd
  have tx : T ≤ ⌊X⌋₊ := Nat.le_floor hX
  have mu := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  change (_*_ : ArithmeticFunction ℝ) n = (1 : ArithmeticFunction ℝ) n at mu
  rw [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.one_apply_ne (by omega : n ≠ 1)] at mu
  have e : harmonicCoeff T X (T/100) n = ∑ d ∈ n.divisors, v d := by
    rw [harmonicCoeff_eq ((Nat.div_le_self T 100).trans tx),divisorSum_eq hn0 (hnt.trans tx)]
    dsimp only [v]
    rw [Finset.sum_sub_distrib]
    change _ = _-(∑ d ∈ n.divisors,(ArithmeticFunction.moebius : ArithmeticFunction ℝ) d)
    rw [mu,sub_zero]
  have sub : F ⊆ n.divisors := fun k h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn0.ne'⟩
  have cut : (∑ k ∈ F,v (n/k)) = ∑ k ∈ n.divisors,v (n/k) := by
    apply Finset.sum_subset sub
    intro k hk hnF
    have kd := Nat.dvd_of_mem_divisors hk
    have big : 100 ≤ k := by
      by_contra! h
      exact hnF (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,h.le⟩,kd⟩)
    have hle : n/k ≤ T/100 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
      ((Nat.mul_le_mul_left (n/k) big).trans ((Nat.div_mul_cancel kd).le.trans hnt))
    simp [v,w,hle]
  rw [e,← Nat.sum_div_divisors,← cut]
  change _ ≤ _*(∑ k ∈ F,(k:ℝ)⁻¹)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have kd := Nat.dvd_of_mem_divisors (sub hk)
  have kp := Nat.pos_of_mem_divisors (sub hk)
  have dpos : 0 < n/k := Nat.div_pos (Nat.le_of_dvd hn0 kd) kp
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have mul : ((n/k:ℕ):ℝ)*k = n := by exact_mod_cast Nat.div_mul_cancel kd
  by_cases small : n/k ≤ T/100
  · simp only [v,w,ite_eq_left small,sub_self,abs_zero]
    positivity
  · have big : (100:ℝ) ≤ (n/k:ℕ) := by
      exact_mod_cast (show 100 ≤ n/k by omega)
    have err := rawWeight_error tp hX hd dpos
    change |u (n/k)-(ArithmeticFunction.moebius (n/k):ℝ)| ≤ _ at err
    simp only [v,w,ite_eq_right small]
    refine err.trans ?_
    rw [← mul]
    field_simp
    linarith only [big]

theorem short_moment {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hX : (T:ℝ) ≤ X)
    (hd : 0 < H X-H T) {b : ℝ} (hb : 0 ≤ b) :
    (T:ℝ)*(∑ n ∈ Icc 2 T,(n:ℝ)^(-(2+b))*(harmonicCoeff T X (T/100) n)^2) ≤
      12*1.01^2/(H X-H T)^2 := by
  let D := H X-H T
  have dp : 0 < D := hd
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have point (n : ℕ) (hn : n ∈ Icc 2 T) :
      (n:ℝ)^(-(2+b))*(harmonicCoeff T X (T/100) n)^2 ≤
        (1.01/((T:ℝ)*D))^2*(smallDivSum n)^2 := by
    have h := short_coeff hT hX hd (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := (mem_Icc.mp hn).1; omega)
    have np : 0 < (n:ℝ) := by linarith
    have p : (n:ℝ)^(-(2+b)) ≤ ((n:ℝ)^2)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_neg np.le]
      apply Real.rpow_le_rpow_of_exponent_le h1
      norm_num
      linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    refine (mul_le_mul p h2 (sq_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [D]
    field_simp
  have sq := (Finset.sum_le_sum point).trans_eq (Finset.mul_sum ..).symm
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => (smallDivSum n)^2)
    (Finset.Icc_subset_Icc_left (by norm_num : (1:ℕ) ≤ 2) : Icc 2 T ⊆ Icc 1 T) (fun _ _ _ => sq_nonneg _)
  have up := (sub.trans (smallDiv_square_mean T))
  refine (mul_le_mul_of_nonneg_left (sq.trans (mul_le_mul_of_nonneg_left up (sq_nonneg _))) tp.le).trans_eq ?_
  dsimp only [D]
  field_simp

end Band2500

namespace Band2500

open Real Complex Finset MeasureTheory
open StageTwoBand.Row28 (H wave wave_mean)

noncomputable def longBound (T X : ℝ) (Q : ℕ) (b : ℝ) : ℝ :=
  let D := H X-H T
  (Real.sqrt ((1+1/b)*Real.exp (b*(Real.log X+9))/D-1)+
   Real.sqrt ((1+1/b)*(2*Q/(T*D))^2*(harmonic Q:ℝ)))^2

noncomputable def momentWeight (T : ℕ) (X b : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then (n:ℝ)^(-(2+b))*(harmonicCoeff T X (T/100) n)^2 else 0

private theorem momentWeight_nonneg (T : ℕ) (X b : ℝ) (n : ℕ) : 0 ≤ momentWeight T X b n := by
  dsimp [momentWeight]
  split_ifs <;> positivity

theorem weighted_moments {T : ℕ} (hT : 10000 ≤ T) {X b : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hb : 0 < b) (N : ℕ) :
    let M := longBound T X (T/100) b
    (∑ n ∈ Icc 1 N,(n:ℝ)*momentWeight T X b n) ≤ M ∧
    (T:ℝ)*(∑ n ∈ Icc 1 N,momentWeight T X b n) ≤ M+12*1.01^2/(H X-H T)^2 := by
  let D := H X-H T
  let M := longBound T X (T/100) b
  let v := momentWeight T X b
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hf' : ⌊(T:ℝ)⌋₊ < ⌊X⌋₊ := by simpa
  have dp : 0 < D := by
    have e : block ⌊(T:ℝ)⌋₊ ⌊X⌋₊ = D := block_eq_harmonic (Nat.floor_mono hTX)
    rw [← e]
    exact Finset.sum_pos (fun k hk => inv_pos.mpr (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1))
      ⟨⌊X⌋₊,mem_Ioc.mpr ⟨hf',le_rfl⟩⟩
  have sets (k : ℕ) : (Icc 1 k).filter (fun n => 2 ≤ n) = Icc 2 k := by
    ext n; simp only [mem_filter,mem_Icc]; omega
  have eq (n : ℕ) (hn : 2 ≤ n) : (n:ℝ)*v n =
      (n:ℝ)^(-(1+b))*(harmonicCoeff T X (T/100) n)^2 := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp only [v,momentWeight]
    rw [ite_eq_left hn,← mul_assoc,show (n:ℝ)*(n:ℝ)^(-(2+b)) = (n:ℝ)^(-(1+b)) by
      conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add np]
      congr 1
      ring]
  have hl : (∑ n ∈ Icc 1 N,(n:ℝ)*v n) ≤ M := by
    have e : (∑ n ∈ Icc 1 N,(n:ℝ)*v n) = ∑ n ∈ Icc 2 N,(n:ℝ)*v n := by
      rw [← sets,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : 2 ≤ n <;> simp [v,momentWeight,h]
    rw [e,Finset.sum_congr rfl (fun n hn => eq n (mem_Icc.mp hn).1)]
    by_cases h : 1 ≤ N
    · exact long_moment tp hTX hf' hb _ _ h
    · have e' : N = 0 := by omega
      rw [e']
      norm_num only [Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 2),Finset.sum_empty]
      exact sq_nonneg _
  have short : (T:ℝ)*(∑ n ∈ Icc 1 T,v n) ≤ 12*1.01^2/D^2 := by
    dsimp only [v,momentWeight]
    rw [← Finset.sum_filter,sets]
    exact short_moment hT hTX dp hb.le
  refine ⟨hl,?_⟩
  let S := Icc 1 N
  have point (n : ℕ) : (T:ℝ)*v n ≤ (if n ≤ T then (T:ℝ)*v n else 0)+(n:ℝ)*v n := by
    by_cases h : n ≤ T
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (momentWeight_nonneg ..))
    · rw [ite_eq_right h,zero_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge h) (momentWeight_nonneg ..)
  have hsum := Finset.sum_le_sum (s := S) (fun n _ => point n)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have sub : S.filter (fun n => n ≤ T) ⊆ Icc 1 T := fun n hn =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := v) sub (fun _ _ _ => momentWeight_nonneg ..)
  change (T:ℝ)*(∑ n ∈ S, v n) ≤ M+12*1.01^2/D^2
  linarith only [hsum,hl,short,mul_le_mul_of_nonneg_left hs tp.le]

end Band2500

namespace Band2500

open Real Complex Finset

noncomputable def bandWeight (T : ℕ) (X : ℝ) (d : ℕ) : ℝ :=
  if d ≤ T/100 then (ArithmeticFunction.moebius d:ℝ) else rawWeight ⌊(T:ℝ)⌋₊ ⌊X⌋₊ d

noncomputable def mollifier (T : ℕ) (X : ℝ) (s : ℂ) : ℂ :=
  ∑ d ∈ Icc 1 ⌊X⌋₊,(bandWeight T X d:ℂ)*Complex.exp (-s*(Real.log d:ℂ))

noncomputable def detectorCoeff (T : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  if 2 ≤ n then (harmonicCoeff T X (T/100) n:ℂ) else 0

theorem detector_series {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hX : (T:ℝ) ≤ X)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (detectorCoeff T X) s (riemannZeta s*mollifier T X s-1) := by
  classical
  let S := Icc 1 ⌊X⌋₊
  let u (d : ℕ) : ℂ := if d ∈ S then (bandWeight T X d:ℂ) else 0
  let e (d : ℕ) : ℂ := if d = 1 then 1 else 0
  have qx : T/100 ≤ ⌊X⌋₊ := (Nat.div_le_self _ _).trans (Nat.le_floor hX)
  have hs' : LSeriesHasSum u s (mollifier T X s) :=
    StageTwoBand.Row28.finite_dirichlet S _ s (fun n h => Nat.ne_of_gt (mem_Icc.mp h).1)
  have h1 := StageTwoBand.Row28.finite_dirichlet {1} (fun _ => 1) s (by simp)
  have he : LSeriesHasSum e s 1 := by simpa [e] using h1
  have hc (n : ℕ) (hn : 0 < n) : (LSeries.convolution (1 : ℕ → ℂ) u) n = (harmonicCoeff T X (T/100) n:ℂ) := by
    rw [LSeries.convolution_def,harmonicCoeff_eq qx]
    simp only [Pi.one_apply,one_mul]
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d => u d)]
    have seteq : n.divisors.filter (fun d => d ∈ S) = S.filter (fun d => d ∣ n) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors]
      have hz := hn.ne'
      tauto
    change (∑ d ∈ n.divisors,if d ∈ S then (bandWeight T X d:ℂ) else 0) =
      ((∑ d ∈ S,if d ∣ n then bandWeight T X d else 0:ℝ):ℂ)
    rw [← Finset.sum_filter,← Finset.sum_filter,seteq,Complex.ofReal_sum]
  have eq : detectorCoeff T X = (LSeries.convolution (1 : ℕ → ℂ) u)-e := by
    funext n
    by_cases hn : 2 ≤ n
    · simp [detectorCoeff,hn,e,hc n (by omega),show n ≠ 1 by omega]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · simp [detectorCoeff,LSeries.convolution_def,e]
      · rw [Pi.sub_apply,hc 1 (by decide),harmonicCoeff_eq qx]
        have hx : 1 ≤ ⌊X⌋₊ := (show 1 ≤ T by omega).trans (Nat.le_floor hX)
        have hq : 1 ≤ T/100 := by omega
        simp [detectorCoeff,e,divisorSum,Nat.dvd_one,hx,hq]
  rw [eq]
  exact ((LSeriesHasSum_one hs).convolution hs').sub he

noncomputable def amplitude (T : ℕ) (X b : ℝ) (n : ℕ) : ℂ :=
  LSeries.term (detectorCoeff T X) ((1+b/2:ℝ):ℂ) n

theorem amplitude_sq (T : ℕ) (X b : ℝ) (n : ℕ) :
    ‖amplitude T X b n‖^2 = momentWeight T X b n := by
  by_cases hn : 2 ≤ n
  · have nz : n ≠ 0 := by omega
    have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
    rw [amplitude,LSeries.norm_term_eq,ite_eq_right nz,detectorCoeff,ite_eq_left hn,Complex.norm_real,
      Real.norm_eq_abs,div_pow,sq_abs,Complex.ofReal_re,← Real.rpow_mul_natCast np.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (1+b/2)*2=2+b by ring,momentWeight,ite_eq_left hn,Real.rpow_neg np.le]
    ring
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;>
      norm_num [amplitude,detectorCoeff,LSeries.term, momentWeight]

end Band2500

namespace Band2500

open Real Complex Finset Filter MeasureTheory
open StageTwoBand.Row28 (wave wave_mean H)
open scoped Topology

/-- Gaussian mean on a whole vertical line, obtained from the finite polynomial estimate. -/
theorem gaussian_lseries {f : ℕ → ℂ} (σ c : ℝ) {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ)
    (hs : ∀ t : ℝ, LSeriesHasSum f ((σ:ℂ)+t*I) (F t)) (B : ℝ)
    (hB : ∀ N : ℕ, let A := LSeries.term f (σ:ℂ)
      Real.sqrt (Real.pi/a)*(∑ n ∈ Icc 1 N, ‖A n‖^2)+
        (2*Real.pi*Real.exp a)*(∑ n ∈ Icc 1 N,(n:ℝ)*‖A n‖^2) ≤ B) :
    Integrable (fun t : ℝ => ‖F t‖^2*Real.exp (-a*(t-c)^2)) ∧
      (∫ t : ℝ, ‖F t‖^2*Real.exp (-a*(t-c)^2)) ≤ B := by
  let A := LSeries.term f (σ:ℂ)
  let w (t : ℝ) := Real.exp (-a*(t-c)^2)
  let V (N : ℕ) (t : ℝ) := ‖wave (Icc 1 N) A t‖^2*w t
  have term (n : ℕ) (t : ℝ) :
      LSeries.term f ((σ:ℂ)+t*I) n = A n*Complex.exp (-(Real.log n:ℂ)*t*I) := by
    by_cases hn : n = 0
    · simp [hn,A]
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn,show A n = f n/(n:ℂ)^(σ:ℂ) from LSeries.term_of_ne_zero hn f _,
      Complex.cpow_def_of_ne_zero h,Complex.cpow_def_of_ne_zero h,← Complex.natCast_log]
    simp only [div_eq_mul_inv,← Complex.exp_neg]
    rw [mul_assoc,← Complex.exp_add]; congr 2; ring
  have part (N : ℕ) (t : ℝ) : wave (Icc 1 N) A t =
      ∑ n ∈ range (N+1),LSeries.term f ((σ:ℂ)+t*I) n := by
    unfold wave
    simp_rw [← term]
    rw [show range (N+1) = insert 0 (Icc 1 N) by ext n; simp; omega,
      Finset.sum_insert (by simp),LSeries.term_zero,zero_add]
  have cv (t : ℝ) : Tendsto (fun N => V N t) atTop (𝓝 (‖F t‖^2*w t)) := by
    have h := (hs t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [V,part,Function.comp_def] using (h.norm.pow 2).mul_const (w t)
  have sm : Summable (fun n => ‖A n‖) := by
    have h := (hs 0).summable.norm
    simpa [A] using h
  let L := ∑' n, ‖A n‖
  have cf (N : ℕ) : Continuous (V N) := by dsimp [V,w,wave]; fun_prop
  have dom (N : ℕ) (t : ℝ) : ‖V N t‖ ≤ L^2*w t := by
    have h : ‖wave (Icc 1 N) A t‖ ≤ L := by
      unfold wave
      refine (norm_sum_le _ _).trans (le_trans ?_ (sm.sum_le_tsum (Icc 1 N) (fun n _ => norm_nonneg _)))
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_exp]
      simp [Complex.mul_im,Complex.mul_re,-Complex.natCast_log]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ V N t by dsimp [V,w]; positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (Real.exp_pos _).le
  have hi : Integrable (fun t => L^2*w t) := ((integrable_exp_neg_mul_sq ha).comp_sub_right c).const_mul _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n => (cf n).aestronglyMeasurable)
    (Eventually.of_forall cv)) (Eventually.of_forall fun t => le_of_tendsto (cv t).norm
    (Eventually.of_forall fun n => dom n t)),?_⟩
  have lim := tendsto_integral_of_dominated_convergence (fun t => L^2*w t) (fun n => (cf n).aestronglyMeasurable)
    hi (fun n => Eventually.of_forall (dom n)) (Eventually.of_forall cv)
  exact le_of_tendsto lim (Eventually.of_forall fun n => (wave_mean n A ha c).trans (hB n))

theorem right_gaussian {T : ℕ} (hT : 10000 ≤ T) {X b : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hb : 0 < b) :
    let r := 1+b/2
    let F (t : ℝ) := riemannZeta ((r:ℂ)+t*I)*mollifier T X ((r:ℂ)+t*I)-1
    let V (t : ℝ) := ‖F t‖^2*Real.exp (-(2/(T:ℝ)^2)*(t-(T:ℝ)/2)^2)
    Integrable V ∧ (∫ t : ℝ,V t) ≤ 7.539*longBound T X (T/100) b+
      1.254*(12*1.01^2/(H X-H T)^2) := by
  let r := 1+b/2
  let a := 2/(T:ℝ)^2
  have tr : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have tp : (0:ℝ) < T := by linarith
  have ap : 0 < a := by dsimp [a]; positivity
  apply gaussian_lseries r ((T:ℝ)/2) ap _ (fun t => detector_series hT hTX (by
    simp [r,Complex.add_re,Complex.mul_re]; linarith)) _
  intro N
  change Real.sqrt (Real.pi/a)*(∑ n ∈ Icc 1 N,‖amplitude T X b n‖^2)+
    (2*Real.pi*Real.exp a)*(∑ n ∈ Icc 1 N,(n:ℝ)*‖amplitude T X b n‖^2) ≤ _
  simp_rw [amplitude_sq]
  have da : Real.sqrt (Real.pi/a) ≤ 1.254*T := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    dsimp [a]
    rw [div_div_eq_mul_div]
    nlinarith only [mul_nonneg (sq_nonneg (T:ℝ)) (sub_nonneg.mpr Real.pi_lt_d4.le)]
  have amax : a ≤ 0.000001 := by
    dsimp [a]; rw [div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) tr 2]
  have ea := Real.exp_bound_div_one_sub_of_interval ap.le (by linarith : a < 1)
  have ea' : Real.exp a ≤ 1.00001 := ea.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have ca : 2*Real.pi*Real.exp a ≤ 6.285 := by
    linarith [mul_le_mul Real.pi_lt_d4.le ea' (Real.exp_pos _).le (by norm_num)]
  have m := weighted_moments hT hTX hf hb N
  have d := mul_le_mul_of_nonneg_right da (Finset.sum_nonneg (s := Icc 1 N) fun n _ => momentWeight_nonneg T X b n)
  have u := mul_le_mul ca m.1 (Finset.sum_nonneg (fun n _ =>
    mul_nonneg (Nat.cast_nonneg n) (momentWeight_nonneg T X b n))) (by norm_num : (0:ℝ) ≤ 6.285)
  linarith only [d,u,mul_le_mul_of_nonneg_left m.2 (by norm_num : (0:ℝ) ≤ 1.254)]

end Band2500

namespace Band2500

open Real Complex
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds
open scoped ComplexConjugate

noncomputable def leftZ (T : ℝ) := max 106 (1.02*(T/3.14)^(1/4:ℝ)*Real.log (2*T))
noncomputable def window (T k t : ℝ) := Real.exp (-k*((t-T/2)/T)^2)

theorem left_zeta_growth {T : ℝ} (hT : 10000 ≤ T) (t : ℝ) (ht : 0 ≤ t) :
    ‖riemannZeta ((1/2:ℂ)+t*I)‖ ≤ leftZ T*(max 1 (t/(2*T)))^2 := by
  let s := (1/2:ℂ)+t*I
  let v := max 1 (t/(2*T))
  have tp : 0 < T := by linarith
  have hv : 1 ≤ v := le_max_left .. 
  have vp : 0 < v := by linarith
  have vz : 1 ≤ v^2 := by nlinarith [sq_nonneg (v-1)]
  have lim : t ≤ 2*T*v := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*T)).mp (show t/(2*T) ≤ v from le_max_right ..)
    linarith
  have sr : s.re = 1/2 := by simp [s]
  by_cases small : t ≤ 50
  · have hn : s ≠ 1 := by intro e; rw [e] at sr; norm_num at sr
    have z := BacklundLowRange.norm_zeta_le_of_re_pos (s := s) (by rw [sr]; norm_num) hn
    have h₂ : 1/2 ≤ ‖s-1‖ := by have h := Complex.abs_re_le_norm (s-1); norm_num [sr] at h; exact h
    have h₃ : ‖s‖ ≤ ‖s-1‖+1 := by simpa only [sub_add_cancel,norm_one] using norm_add_le (s-1) (1:ℂ)
    have h₄ : ‖s‖/‖s-1‖ ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h₅ := Complex.norm_le_abs_re_add_abs_im s
    simp [s,abs_of_nonneg ht] at h₅
    rw [sr] at z
    change ‖riemannZeta s‖ ≤ leftZ T*v^2
    refine (show ‖riemannZeta s‖ ≤ 106 by linarith).trans ?_
    have hZ : 106 ≤ leftZ T := le_max_left .. 
    simpa using mul_le_mul hZ vz zero_le_one (by linarith : 0 ≤ leftZ T)
  have eb := BacklundStrip.norm_zeta_strip_le (σ := 1/2) (by norm_num) (by norm_num) (show 50 ≤ t by linarith)
  have pref : t^2/(t^2-4) ≤ 1.02 := by
    have t2 : 2500 ≤ t^2 := by nlinarith [sq_nonneg (t-50)]
    rw [div_le_iff₀ (by linarith)]; linarith
  have vp4 : v ≤ v^4 := by simpa using pow_le_pow_right₀ hv (by decide : 1 ≤ 4)
  have hdiv : t/(2*Real.pi) ≤ (T/3.14)*v^4 := by
    have p : 3.14 < Real.pi := by linarith [Real.pi_gt_d4]
    rw [div_le_iff₀ (by positivity)]
    calc t ≤ 2*T*v := lim
         _ ≤ 2*T*v^4 := by gcongr
         _ ≤ (T/3.14)*v^4*(2*Real.pi) := by
           rw [show 2*T*v^4 = (T/3.14)*v^4*(2*3.14) by ring]
           gcongr
  have bound := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul vp.le] at bound
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*(1/4) = 1 by norm_num,Real.rpow_one] at bound
  have lg2 : 1 ≤ Real.log (2*T) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
  have lg : Real.log t ≤ Real.log (2*T)*v := by
    have h := Real.log_le_log (by linarith : 0 < t) lim
    rw [Real.log_mul (by positivity) vp.ne'] at h
    nlinarith only [h,Real.log_le_sub_one_of_pos vp,mul_nonneg (sub_nonneg.mpr lg2) (sub_nonneg.mpr hv)]
  norm_num at eb
  change _ ≤ leftZ T*v^2
  calc _ ≤ _ := eb
       _ ≤ (1.02*((T/3.14)^(1/4:ℝ)*v))*(Real.log (2*T)*v) := by
         apply mul_le_mul _ lg (Real.log_nonneg (by linarith)) (by positivity)
         apply mul_le_mul pref _ (by positivity) (by norm_num)
         simpa only [show (157/50:ℝ) = 3.14 by norm_num] using bound
       _ = (1.02*(T/3.14)^(1/4:ℝ)*Real.log (2*T))*v^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

theorem left_zeta_gaussian {T : ℝ} (hT : 10000 ≤ T) (t : ℝ) :
    ‖riemannZeta ((1/2:ℂ)+t*I)‖^2 * window T 2 t ≤ (leftZ T)^2*window T 1 t := by
  let u := (t-T/2)/T
  let v := max 1 (|t|/(2*T))
  have tp : 0 < T := by linarith
  have hv : 1 ≤ v := le_max_left ..
  have vp : 0 < v := by linarith
  have h := left_zeta_growth hT |t| (abs_nonneg t)
  have normAbs : ‖riemannZeta ((1/2:ℂ)+((|t|:ℝ):ℂ)*I)‖ = ‖riemannZeta ((1/2:ℂ)+t*I)‖ := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht]
      have e : (1/2:ℂ)+((-t:ℝ):ℂ)*I = conj ((1/2:ℂ)+t*I) := by simp [map_ofNat]
      rw [e,riemannZeta_conj,Complex.norm_conj]
  rw [normAbs] at h
  change _ ≤ leftZ T*v^2 at h
  have ln : 4*Real.log v ≤ u^2 := by
    by_cases sm : |t|/(2*T) ≤ 1
    · simp [show v=1 from max_eq_left sm,sq_nonneg]
    · have vv : v = |t|/(2*T) := max_eq_right (by linarith)
      have l := Real.log_le_sub_one_of_pos vp
      have e : u = t/T-1/2 := by dsimp [u]; field_simp
      rw [e]
      rcases le_total 0 t with ht|ht
      · rw [vv,abs_of_nonneg ht] at l ⊢
        have e' : t/(2*T) = (t/T)/2 := by ring
        rw [e'] at l ⊢
        nlinarith only [l,sq_nonneg (t/T-1.5)]
      · rw [vv,abs_of_nonpos ht] at l ⊢
        have e' : -t/(2*T) = -(t/T)/2 := by ring
        rw [e'] at l ⊢
        nlinarith only [l,sq_nonneg (t/T+0.5)]
  have ev := Real.exp_le_exp.mpr ln
  rw [show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log vp] at ev
  have p := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h2 : ‖riemannZeta ((1/2:ℂ)+t*I)‖^2 ≤ (leftZ T)^2*Real.exp (u^2) := by
    rw [mul_pow,← pow_mul] at p
    exact p.trans (mul_le_mul_of_nonneg_left ev (sq_nonneg _))
  have w : Real.exp (u^2)*window T 2 t = window T 1 t := by
    dsimp [window,u]; rw [← Real.exp_add]; congr 1; ring
  rw [← w,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end Band2500

namespace Band2500

open Real Complex Finset MeasureTheory
open StageTwoBand.Row28 (H wave wave_mean)

theorem bandWeight_abs {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) {d : ℕ} (hd : d ∈ Icc 1 ⌊X⌋₊) : |bandWeight T X d| ≤ 1.5 := by
  have tr : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have tp : 0 < (T:ℝ) := by linarith
  have xp := tp.trans_le hTX
  have dp : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have dx : (d:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le xp.le)
  have hm : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  by_cases hsmall : d ≤ T/100
  · simpa only [bandWeight,ite_eq_left hsmall] using hm.trans (by norm_num : (1:ℝ) ≤ 1.5)
  have he := (abs_le.mp (harmonic_block_error tp hTX)).1
  have inv : 1/(T:ℝ) ≤ 0.01 := by rw [div_le_iff₀ tp]; linarith
  have den : 0 < H X-H T := by linarith
  have num := sub_le_sub (harmonic_floor_le_one_add_log (X/d) ((one_le_div dp).mpr dx))
    (log_le_harmonic_floor ((T:ℝ)/d) (by positivity))
  have hb : block (⌊(T:ℝ)⌋₊/d) (⌊X⌋₊/d) = H (X/d)-H ((T:ℝ)/d) := by
    simp only [H,Nat.floor_div_natCast]
    exact block_eq_harmonic (Nat.div_le_div_right (Nat.floor_mono hTX))
  have nb : 0 ≤ block (⌊(T:ℝ)⌋₊/d) (⌊X⌋₊/d) := Finset.sum_nonneg fun _ _ => by positivity
  change H (X/d)-H ((T:ℝ)/d) ≤ _ at num
  rw [Real.log_div xp.ne' dp.ne',Real.log_div tp.ne' dp.ne'] at num
  rw [Real.log_div xp.ne' tp.ne'] at he hlog
  rw [bandWeight,ite_eq_right hsmall,rawWeight,abs_mul,abs_div,abs_of_nonneg nb,
    show block ⌊(T:ℝ)⌋₊ ⌊X⌋₊ = H X-H T from block_eq_harmonic (Nat.floor_mono hTX),abs_of_pos den]
  refine (mul_le_mul_of_nonneg_right hm (div_nonneg nb den.le)).trans ?_
  rw [one_mul,div_le_iff₀ den,hb]
  linarith

theorem left_polynomial {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) :
    let V (t : ℝ) := ‖mollifier T X ((1/2:ℂ)+t*I)‖^2*window T 1 t
    Integrable V ∧ (∫ t : ℝ,V t) ≤ 2.25*(1.773*T*(1+Real.log X)+6.285*X) := by
  let A (n : ℕ) : ℂ := (bandWeight T X n:ℂ)/(Real.sqrt n:ℂ)
  let S := Icc 1 ⌊X⌋₊
  have tr : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have tp : 0 < (T:ℝ) := by linarith
  have xp := tp.trans_le hTX
  have hw (t : ℝ) : mollifier T X ((1/2:ℂ)+t*I) = wave S A t := by
    apply Finset.sum_congr rfl
    intro n hn
    have np : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have e : Real.exp (-Real.log n/2) = (Real.sqrt n)⁻¹ := by
      rw [neg_div,Real.exp_neg,Real.exp_half,Real.exp_log np]
    have hc : Complex.exp (-(Real.log n:ℂ)/2) = ((Real.sqrt n:ℂ))⁻¹ := by exact_mod_cast e
    rw [show -((1/2:ℂ)+t*I)*(Real.log n:ℂ) = -(Real.log n:ℂ)/2 + (-(Real.log n:ℂ)*t*I) by ring,
      Complex.exp_add,hc]
    dsimp only [A]; ring
  let a := 1/(T:ℝ)^2
  have ap : 0 < a := by dsimp [a]; positivity
  have win (t : ℝ) : window T 1 t = Real.exp (-a*(t-(T:ℝ)/2)^2) := by
    dsimp [a,window]; congr 1; ring
  have pw (n : ℕ) (hn : n ∈ S) : ‖A n‖^2 ≤ 2.25/(n:ℝ) := by
    have h := bandWeight_abs hT hTX hlog hn
    rw [show ‖A n‖ = |bandWeight T X n|/Real.sqrt n by simp [A,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)],
      div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2]) (Nat.cast_nonneg _)
  have d : (∑ n ∈ S, ‖A n‖^2) ≤ 2.25*(1+Real.log X) := by
    have h := Finset.sum_le_sum pw
    simp only [div_eq_mul_inv,← Finset.mul_sum] at h
    have z := harmonic_floor_le_one_add_log X (by linarith)
    rw [harmonic_eq_sum_Icc] at z
    push_cast at z
    exact h.trans (mul_le_mul_of_nonneg_left z (by norm_num))
  have e : (∑ n ∈ S,(n:ℝ)*‖A n‖^2) ≤ 2.25*X := by
    calc _ ≤ ∑ _n ∈ S,(2.25:ℝ) := by
          apply Finset.sum_le_sum; intro n hn
          have np : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
          exact (mul_le_mul_of_nonneg_left (pw n hn) np.le).trans_eq (by field_simp)
         _ ≤ _ := by
          simp only [S,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
          linarith [Nat.floor_le xp.le]
  have d' : Real.sqrt (Real.pi/a) ≤ 1.773*T := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    dsimp [a]; rw [div_div_eq_mul_div]
    nlinarith only [mul_nonneg (sq_nonneg (T:ℝ)) (sub_nonneg.mpr Real.pi_lt_d4.le)]
  have amax : a ≤ 0.000001 := by
    dsimp [a]; rw [div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) tr 2]
  have ea := Real.exp_bound_div_one_sub_of_interval ap.le (by linarith : a < 1)
  have ea' : Real.exp a ≤ 1.00001 := ea.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have ca : 2*Real.pi*Real.exp a ≤ 6.285 := by
    linarith [mul_le_mul Real.pi_lt_d4.le ea' (Real.exp_pos _).le (by norm_num)]
  dsimp only
  simp_rw [hw,win]
  let L := ∑ n ∈ S, ‖A n‖
  have lin (t : ℝ) : ‖wave S A t‖ ≤ L := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul,Complex.norm_exp]
    simp [Complex.mul_im,Complex.mul_re,-Complex.natCast_log]
  constructor
  · apply (((integrable_exp_neg_mul_sq ap).comp_sub_right ((T:ℝ)/2)).const_mul (L^2)).mono'
      (Continuous.aestronglyMeasurable (by unfold wave; fun_prop))
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (lin t) 2) (Real.exp_pos _).le
  · refine (wave_mean ⌊X⌋₊ A ap ((T:ℝ)/2)).trans ?_
    have h₁ := mul_le_mul d' d (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h₂ := mul_le_mul ca e (Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (by norm_num)
    linarith only [h₁,h₂]

end Band2500

namespace Band2500

open Complex Real MeasureTheory
open StageTwoBand.Row28 (H)

theorem mollifier_diff (T : ℕ) (X : ℝ) : Differentiable ℂ (mollifier T X) := by
  unfold mollifier
  fun_prop

theorem left_gaussian {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) :
    let F (t : ℝ) := riemannZeta ((1/2:ℂ)+t*I)*mollifier T X ((1/2:ℂ)+t*I)-1
    let V (t : ℝ) := ‖F t‖^2*window T 2 t
    Integrable V ∧ (∫ t : ℝ,V t) ≤
      4.5*(leftZ T)^2*(1.773*T*(1+Real.log X)+6.285*X)+2.508*T := by
  let F (t : ℝ) := riemannZeta ((1/2:ℂ)+t*I)*mollifier T X ((1/2:ℂ)+t*I)-1
  let P (t : ℝ) := ‖mollifier T X ((1/2:ℂ)+t*I)‖^2*window T 1 t
  let K := 2*(leftZ T)^2
  have tr : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have tp : (0:ℝ) < T := by linarith
  have ha : 0 < 2/(T:ℝ)^2 := by positivity
  have wp (t : ℝ) : window T 2 t = Real.exp (-(2/(T:ℝ)^2)*(t-(T:ℝ)/2)^2) := by
    dsimp [window]; congr 1; ring
  have hi : Integrable (window T 2) := by
    rw [funext wp]
    exact (integrable_exp_neg_mul_sq ha).comp_sub_right ((T:ℝ)/2)
  have val : (∫ t : ℝ,window T 2 t) ≤ 1.254*T := by
    rw [funext wp,integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(2/(T:ℝ)^2)*t^2)) ((T:ℝ)/2),
      integral_gaussian]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [div_div_eq_mul_div]
    nlinarith only [mul_nonneg (sq_nonneg (T:ℝ)) (sub_nonneg.mpr Real.pi_lt_d4.le)]
  obtain ⟨hp,bp⟩ := left_polynomial hT hTX hlog
  change Integrable P at hp
  change (∫ t : ℝ,P t) ≤ _ at bp
  let G (t : ℝ) := K*P t+2*window T 2 t
  have hG : Integrable G := (hp.const_mul K).add (hi.const_mul 2)
  have maj (t : ℝ) : ‖F t‖^2*window T 2 t ≤ G t := by
    let s := (1/2:ℂ)+t*I
    have h := norm_sub_le (riemannZeta s*mollifier T X s) (1:ℂ)
    rw [norm_one,norm_mul] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    have err : ‖F t‖^2 ≤ 2*‖riemannZeta s‖^2*‖mollifier T X s‖^2+2 := by
      change ‖riemannZeta s*mollifier T X s-1‖^2 ≤ _
      nlinarith only [h',sq_nonneg (‖riemannZeta s‖*‖mollifier T X s‖-1)]
    have z := left_zeta_gaussian tr t
    change ‖riemannZeta s‖^2*window T 2 t ≤ _ at z
    change _ ≤ (2*(leftZ T)^2)*(‖mollifier T X s‖^2*window T 1 t)+2*window T 2 t
    nlinarith only [mul_le_mul_of_nonneg_right z (sq_nonneg ‖mollifier T X s‖),
      mul_le_mul_of_nonneg_right err (show 0 ≤ window T 2 t from (Real.exp_pos _).le)]
  have hc : Continuous F := by
    have c : Continuous (fun t : ℝ => riemannZeta ((1/2:ℂ)+t*I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      apply (differentiableAt_riemannZeta _).continuousAt.comp (f := fun v : ℝ => (1/2:ℂ)+v*I) (by fun_prop)
      intro e
      have h := congrArg Complex.re e
      norm_num at h
    exact (c.mul ((mollifier_diff T X).continuous.comp (f := fun t : ℝ => (1/2:ℂ)+t*I) (by fun_prop))).sub continuous_const
  have hF : Integrable (fun t => ‖F t‖^2*window T 2 t) := hG.mono'
    ((hc.norm.pow 2).mul (by unfold window; fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ‖F t‖^2*window T 2 t from
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact maj t)
  refine ⟨hF,(integral_mono hF hG maj).trans ?_⟩
  dsimp only [G]
  rw [integral_add (hp.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  have b := mul_le_mul_of_nonneg_left bp (by positivity : 0 ≤ 2*(leftZ T)^2)
  dsimp only [K]
  linarith only [val,b]

end Band2500

namespace Band2500

open Real Complex Set MeasureTheory
open StageTwoBand.Row28 (halfPlane finite_window_three_lines)
open scoped Interval Topology

/-- Finite-window squared L² three-lines inequality with two distinct boundary budgets. -/
theorem window_log_convex {F : ℂ → ℂ} {l m r a b L R : ℝ}
    (hf : AnalyticOnNhd ℂ F halfPlane) (hl : 0 < l) (hm : l ≤ m) (hr : m ≤ r)
    (hlr : l < r) (hab : a ≤ b) (hL : 0 < L) (hR : 0 < R)
    (hbdd : ∃ K, ∀ z : ℂ, z.re ∈ Icc l r → ‖F z‖ ≤ K)
    (left : ∀ z : ℂ, z.re = l → (∫ t in a..b, ‖F (z+t*I)‖^2) ≤ L)
    (right : ∀ z : ℂ, z.re = r → (∫ t in a..b, ‖F (z+t*I)‖^2) ≤ R) :
    let θ := (r-m)/(r-l)
    (∫ t in a..b, ‖F ((m:ℂ)+t*I)‖^2) ≤ Real.exp (θ*Real.log L+(1-θ)*Real.log R) := by
  let k := (Real.log L-Real.log R)/(2*(r-l))
  let θ := (r-m)/(r-l)
  let G (z : ℂ) := Complex.exp ((k:ℂ)*(z-(m:ℂ)))*F z
  have hG : AnalyticOnNhd ℂ G halfPlane := fun z hz => (show AnalyticAt ℂ
    (fun z : ℂ => Complex.exp ((k:ℂ)*(z-(m:ℂ)))) z by fun_prop).mul (hf z hz)
  have sc (z : ℂ) : ‖G z‖ = Real.exp (k*(z.re-m))*‖F z‖ := by
    simp [G,Complex.norm_exp,Complex.mul_re]
  have eq (z : ℂ) : (∫ t in a..b, ‖G (z+t*I)‖^2) =
      Real.exp (2*k*(z.re-m))*(∫ t in a..b, ‖F (z+t*I)‖^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change ‖G (z+t*I)‖^2 = Real.exp (2*k*(z.re-m))*‖F (z+t*I)‖^2
    rw [sc,mul_pow,← Real.exp_nat_mul]
    simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Nat.cast_ofNat,mul_assoc]
  obtain ⟨K,hK⟩ := hbdd
  have bounded : ∃ C, ∀ z : ℂ, z.re ∈ Icc l r → ‖G z‖ ≤ C := by
    let C := max (k*(l-m)) (k*(r-m))
    refine ⟨Real.exp C*K,fun z hz => ?_⟩
    rw [sc]
    apply mul_le_mul _ (hK z hz) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    by_cases hk : 0 ≤ k
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 m) hk).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left (sub_le_sub_right hz.1 m) (le_of_not_ge hk)).trans (le_max_left ..)
  have el : 2*k*(l-m) + Real.log L = θ*Real.log L+(1-θ)*Real.log R := by
    dsimp [k,θ]; field_simp [sub_ne_zero.mpr hlr.ne']; ring
  have er : 2*k*(r-m) + Real.log R = θ*Real.log L+(1-θ)*Real.log R := by
    dsimp [k,θ]; field_simp [sub_ne_zero.mpr hlr.ne']; ring
  have h := finite_window_three_lines hG hl hm hr hlr hab
    (Real.exp_pos (θ*Real.log L+(1-θ)*Real.log R)) bounded (fun z hz => ?_)
  · simpa [eq] using h
  · rw [eq]
    rcases hz with hz|hz
    · rw [hz,← el,Real.exp_add,Real.exp_log hL]
      exact mul_le_mul_of_nonneg_left (left z hz) (Real.exp_pos _).le
    · rw [hz,← er,Real.exp_add,Real.exp_log hR]
      exact mul_le_mul_of_nonneg_left (right z hz) (Real.exp_pos _).le

end Band2500

namespace Band2500

open Real Complex Set MeasureTheory
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit
open StageTwoBand.Row28 (halfPlane)
open scoped Interval Topology

noncomputable def regular (M : ℂ → ℂ) (z : ℂ) := (zetaF z*M z-(z-1))/(z+1)
noncomputable def damp (M : ℂ → ℂ) (T m : ℝ) (z : ℂ) :=
  regular M z*Complex.exp ((z-(m:ℂ)-((T/2:ℝ):ℂ)*I)^2/((T:ℂ)^2))

private theorem damp_analytic {M : ℂ → ℂ} (hM : Differentiable ℂ M) (T m : ℝ) :
    AnalyticOnNhd ℂ (damp M T m) halfPlane := by
  intro z hz
  have hn : z+1 ≠ 0 := by
    intro h; have e := congrArg Complex.re h; change 0 < z.re at hz; simp at e; linarith
  have d : AnalyticAt ℂ (regular M) z :=
    (((differentiable_zetaF.analyticAt z).mul (hM.analyticAt z)).sub
      (analyticAt_id.sub analyticAt_const)).div (analyticAt_id.add analyticAt_const) hn
  apply d.mul
  fun_prop

private theorem regular_eq (M : ℂ → ℂ) {z : ℂ} (hn : z ≠ 1) :
    regular M z = ((z-1)/(z+1))*(riemannZeta z*M z-1) := by
  rw [regular,zetaF_of_ne hn]; ring

private theorem damp_norm (M : ℂ → ℂ) (T m : ℝ) (z : ℂ) : ‖damp M T m z‖ =
    ‖regular M z‖*Real.exp ((z.re-m)^2/T^2-((z.im-T/2)/T)^2) := by
  rw [damp,norm_mul,Complex.norm_exp]
  congr 2
  rw [show (T:ℂ)^2 = ((T^2:ℝ):ℂ) by push_cast; rfl]
  simp [div_eq_mul_inv,pow_two,Complex.mul_re,Complex.mul_im]
  by_cases h : T = 0
  · simp [h]
  · field_simp [h]

private theorem damp_sq (M : ℂ → ℂ) (T m : ℝ) (z : ℂ) : ‖damp M T m z‖^2 =
    ‖regular M z‖^2*Real.exp (2*((z.re-m)^2/T^2))*window T 2 z.im := by
  rw [damp_norm,mul_pow,← Real.exp_nat_mul,mul_assoc,window,← Real.exp_add]
  congr 2
  push_cast
  ring

private theorem coord (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring

private theorem regular_contract (M : ℂ → ℂ) {z : ℂ} (hs : 0 ≤ z.re) (hn : z ≠ 1) :
    ‖regular M z‖^2 ≤ ‖riemannZeta z*M z-1‖^2 := by
  rw [regular_eq M hn,norm_mul,mul_pow,norm_div,div_pow]
  have d : 0 < ‖z+1‖^2 := by rw [coord]; simp; nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have e : ‖z-1‖^2 ≤ ‖z+1‖^2 := by rw [coord,coord]; simp; linarith
  simpa using mul_le_mul_of_nonneg_right ((div_le_one d).mpr e) (sq_nonneg ‖riemannZeta z*M z-1‖)

private theorem damp_bounded {M : ℂ → ℂ} {T m r : ℝ} (hT : 10000 ≤ T) (hm : m ∈ Icc (1/2) 1)
    (hr : r ≤ 1.5) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ z : ℂ, 1/2 ≤ z.re → ‖M z‖ ≤ B) :
    ∃ K, ∀ z : ℂ, z.re ∈ Icc (1/2) r → ‖damp M T m z‖ ≤ K := by
  let K := 5*(B+1)*(6+2*T^2)*Real.exp 1
  refine ⟨K,fun z hz => ?_⟩
  have tp : 0 < T := by linarith
  let u := (z.im-T/2)/T
  have hu : z.im = T*u+T/2 := by dsimp [u]; field_simp; ring
  have sub : ‖z-1‖ ≤ ‖z‖+1 := by simpa using norm_sub_le z (1:ℂ)
  have den : 1 ≤ ‖z+1‖ := by
    have h := (le_abs_self (z+1).re).trans (Complex.abs_re_le_norm (z+1))
    simp at h; linarith [hz.1]
  have hzf := norm_zetaF_le (s := z) (by linarith [hz.1])
  have zz : ‖zetaF z‖ ≤ 4*(1+‖z‖^2) := by
    have he : ‖z‖*‖z-1‖/z.re ≤ 2*‖z‖*(‖z‖+1) := by
      rw [div_le_iff₀ (by linarith [hz.1] : 0 < z.re)]
      nlinarith [mul_le_mul_of_nonneg_left sub (norm_nonneg z),
        mul_nonneg (sub_nonneg.mpr hz.1) (show 0 ≤ 2*‖z‖*(‖z‖+1) by positivity)]
    nlinarith [sq_nonneg (‖z‖-1)]
  have reg : ‖regular M z‖ ≤ 5*(B+1)*(1+‖z‖^2) := by
    rw [regular,norm_div]
    apply (div_le_self (norm_nonneg _) den).trans
    have h := norm_sub_le (zetaF z*M z) (z-1)
    rw [norm_mul] at h
    have p := mul_le_mul zz (hM z hz.1) (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖z‖-1),mul_nonneg hB (sq_nonneg ‖z‖)]
  have bound : 1+‖z‖^2 ≤ (6+2*T^2)*(1+u^2) := by
    rw [coord]
    have x : z.re^2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith [hz.2] : 0 ≤ 2-z.re) (by linarith [hz.1] : 0 ≤ 2+z.re)]
    rw [hu]; nlinarith [sq_nonneg (T*u-T/2),sq_nonneg u,sq_nonneg T]
  have off : (z.re-m)^2/T^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg (by linarith [hz.2,hm.1] : 0 ≤ 1-(z.re-m))
      (by linarith [hz.1,hm.2] : 0 ≤ 1+(z.re-m)),sq_nonneg (T-1)]
  rw [damp_norm,Real.exp_sub,← mul_div_assoc]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc _ ≤ (5*(B+1)*((6+2*T^2)*(1+u^2)))*Real.exp 1 :=
          mul_le_mul (reg.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
            (Real.exp_le_exp.mpr off) (Real.exp_pos _).le (by positivity)
       _ = K*(u^2+1) := by dsimp [K]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by dsimp [K]; positivity)

private theorem remove_damp {M : ℂ → ℂ} {T m t : ℝ} (hT : 10000 ≤ T) (hm : m ≤ 1)
    (ht : t ∈ Icc 100 T) :
    ‖riemannZeta ((m:ℂ)+t*I)*M ((m:ℂ)+t*I)-1‖^2 ≤ 1.65*‖damp M T m ((m:ℂ)+t*I)‖^2 := by
  let z := (m:ℂ)+t*I
  have re : z.re = m := by simp [z]
  have im : z.im = t := by simp [z]
  have hn : z ≠ 1 := by intro e; rw [e] at im; simp at im; linarith [ht.1]
  have bot : 10000 ≤ ‖z-1‖^2 := by rw [coord]; simp [im]; nlinarith [sq_nonneg (z.re-1),sq_nonneg (t-100),ht.1]
  have ratio : ‖z+1‖^2 ≤ 1.0004*‖z-1‖^2 := by
    have e : ‖z+1‖^2 = ‖z-1‖^2+4*m := by rw [coord,coord]; simp [re]; ring
    linarith
  have pos : 0 < ‖z+1‖^2 := by rw [coord]; simp [im]; nlinarith [sq_nonneg (z.re+1),sq_nonneg (t-100),ht.1]
  have pole : ‖riemannZeta z*M z-1‖^2 ≤ 1.0004*‖regular M z‖^2 := by
    rw [regular_eq M hn,norm_mul,mul_pow,norm_div,div_pow,← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by rw [← mul_div_assoc,le_div_iff₀ pos,one_mul]; exact ratio)
  let u := (t-T/2)/T
  have tp : 0 < T := by linarith
  have u1 : -(1/2:ℝ) ≤ u := (le_div_iff₀ tp).mpr (by linarith [ht.1])
  have u2 : u ≤ 1/2 := (div_le_iff₀ tp).mpr (by linarith [ht.2])
  have eu : 2*u^2 ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr u2) (sub_nonneg.mpr u1)]
  have ehalf : 1.0004*Real.exp (1/2) < 1.65 := StageTwoBand.Row28.exp_half_cap
  have ep := (Real.exp_le_exp.mpr eu).trans (le_of_lt (show Real.exp (1/2) < 1.65/1.0004 by linarith))
  have eq : ‖damp M T m z‖^2*Real.exp (2*u^2) = ‖regular M z‖^2 := by
    rw [damp_sq,re,im]
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,Real.exp_zero,mul_one]
    rw [mul_assoc,window,← Real.exp_add]
    simp [u]
  rw [← eq] at pole
  change ‖riemannZeta z*M z-1‖^2 ≤ 1.65*‖damp M T m z‖^2
  nlinarith only [pole,mul_le_mul_of_nonneg_left ep (sq_nonneg ‖damp M T m z‖)]

end Band2500

namespace Band2500

open Real Complex Set MeasureTheory
open StageTwoBand.Row28 (halfPlane line_cont H)
open scoped Interval Topology

theorem mollifier_norm {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖mollifier T X s‖ ≤ 3*Real.sqrt X := by
  unfold mollifier
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,1.5*(Real.sqrt n)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have one : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have np : (0:ℝ) < n := by linarith
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
          apply mul_le_mul (bandWeight_abs hT hTX hlog hn) _ (Real.exp_pos _).le (by norm_num)
          rw [← Real.exp_log np,← Real.exp_half,← Real.exp_neg]
          apply Real.exp_le_exp.mpr
          simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
          rw [Real.exp_log np]
          nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.log_nonneg one)]
       _ = _ := (Finset.mul_sum ..).symm
       _ ≤ 3*Real.sqrt X := by
          have h := StageTwoBand.Row28.root_sum ⌊X⌋₊
          have e := Real.sqrt_le_sqrt (Nat.floor_le ((Nat.cast_nonneg T).trans hTX))
          linarith

noncomputable def edgeDensity (M : ℂ → ℂ) (T x t : ℝ) :=
  ‖riemannZeta ((x:ℂ)+t*I)*M ((x:ℂ)+t*I)-1‖^2*window T 2 t

private theorem translated_edge {M : ℂ → ℂ} (hM : Differentiable ℂ M) {T m : ℝ}
    (hT : 10000 ≤ T) (hm : m ∈ Ico (1/2) 1) (x Y : ℝ) (hx : x ∈ Icc (1/2) 1.5) (hn : x ≠ 1)
      (h : Integrable (edgeDensity M T x) ∧ (∫ t : ℝ,edgeDensity M T x t) ≤ Y)
      (z : ℂ) (hz : z.re = x) : (∫ t in (100:ℝ)..T, ‖damp M T m (z+t*I)‖^2) ≤ 1.00001*Y := by
    let k : ℝ := 1.00001
    have hk : 0 < k := by norm_num [k]
    have hab : 100 ≤ T := by linarith
    have hd := damp_analytic hM T m
    have hxp : 0 < x := by linarith [hx.1]
    have line := line_cont hd (show z ∈ halfPlane by change 0 < z.re; rwa [hz])
    have hε : 2*((x-m)^2/T^2) ≤ 0.000001 := by
      have dx : (x-m)^2 ≤ 1 := by
        nlinarith [mul_nonneg (by linarith [hx.2,hm.1] : 0 ≤ 1-(x-m))
          (by linarith [hx.1,hm.2] : 0 ≤ 1+(x-m))]
      have tp : 0 < T := by linarith
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [dx,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) hT 2]
    have scale : Real.exp (2*((x-m)^2/T^2)) ≤ k := by
      apply (Real.exp_le_exp.mpr hε).trans
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.000001) (by norm_num)).trans (by norm_num [k])
    have point (t : ℝ) : ‖damp M T m (z+t*I)‖^2 ≤ k*edgeDensity M T x (t+z.im) := by
      let s := z+(t:ℂ)*I
      have sr : s.re = x := by simpa [s] using hz
      have si : s.im = t+z.im := by simp [s,add_comm]
      have same : (x:ℂ)+((t+z.im:ℝ):ℂ)*I = s := by apply Complex.ext <;> simp [s,hz,add_comm]
      have ne : s ≠ 1 := fun e => hn (sr.symm.trans (by rw [e]; rfl))
      change ‖damp M T m s‖^2 ≤ _
      rw [damp_sq,sr,si,edgeDensity,same,← mul_assoc,mul_comm k]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (regular_contract M (by rw [sr]; exact hxp.le) ne)
        scale (Real.exp_pos _).le (sq_nonneg _)) (Real.exp_pos _).le
    have ds := h.1.comp_add_right z.im
    have mono := intervalIntegral.integral_mono_on hab ((line.norm.pow 2).intervalIntegrable _ _)
      ((ds.const_mul k).intervalIntegrable) (fun t _ => point t)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith : 100+z.im ≤ T+z.im)] at mono
    have sub := setIntegral_le_integral (s := Ioc (100+z.im) (T+z.im)) h.1
      (Filter.Eventually.of_forall (fun t => show 0 ≤ edgeDensity M T x t from mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    exact mono.trans (mul_le_mul_of_nonneg_left (sub.trans h.2) hk.le)

private theorem integral_sq_comparison {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc a b, ‖f t‖^2 ≤ 1.65*‖g t‖^2) :
    (∫ t in a..b, ‖f t‖^2) ≤ 1.65*(∫ t in a..b, ‖g t‖^2) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab ((hf.norm.pow 2).intervalIntegrable a b)
    (((hg.norm.pow 2).const_mul 1.65).intervalIntegrable a b) h

private theorem integral_remove {M : ℂ → ℂ} (hM : Differentiable ℂ M) {T m : ℝ}
    (hT : 10000 ≤ T) (hm : m ∈ Ico (1/2) 1) :
    (∫ t in (100:ℝ)..T, ‖riemannZeta ((m:ℂ)+t*I)*M ((m:ℂ)+t*I)-1‖^2) ≤
    1.65*(∫ t in (100:ℝ)..T, ‖damp M T m ((m:ℂ)+t*I)‖^2) := by
  have hab : 100 ≤ T := by linarith
  have hd := damp_analytic hM T m
  have cont : Continuous (fun t : ℝ => riemannZeta ((m:ℂ)+t*I)*M ((m:ℂ)+t*I)-1) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ne : (m:ℂ)+t*I ≠ 1 := by intro e; have h := congrArg Complex.re e; simp at h; linarith [hm.2]
    exact (((differentiableAt_riemannZeta ne).continuousAt.mul (hM _).continuousAt).sub continuousAt_const).comp
      (f := fun t : ℝ => (m:ℂ)+t*I) (by fun_prop)
  have lc := line_cont hd (show (m:ℂ) ∈ halfPlane by change 0 < m; linarith [hm.1])
  exact integral_sq_comparison hab cont lc (fun t ht => remove_damp (M := M) hT hm.2.le ht)

theorem energy_of_edges {M : ℂ → ℂ} (hM : Differentiable ℂ M) {T m r L R : ℝ}
    (hT : 10000 ≤ T) (hm : m ∈ Ico (1/2) 1) (hr : r ∈ Ioc 1 1.5) (hL : 0 < L) (hR : 0 < R)
    (bounded : ∃ B, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.re → ‖M z‖ ≤ B)
    (left : Integrable (edgeDensity M T (1/2)) ∧ (∫ t : ℝ,edgeDensity M T (1/2) t) ≤ L)
    (right : Integrable (edgeDensity M T r) ∧ (∫ t : ℝ,edgeDensity M T r t) ≤ R) :
    let θ := (r-m)/(r-1/2)
    (∫ t in (100:ℝ)..T, ‖riemannZeta ((m:ℂ)+t*I)*M ((m:ℂ)+t*I)-1‖^2) ≤
      1.651*Real.exp (θ*Real.log L+(1-θ)*Real.log R) := by
  let k : ℝ := 1.00001
  let θ := (r-m)/(r-1/2)
  have hk : 0 < k := by norm_num [k]
  have hab : 100 ≤ T := by linarith
  have hd := damp_analytic hM T m
  obtain ⟨B,hB,mb⟩ := bounded
  have bnd := damp_bounded hT ⟨hm.1,hm.2.le⟩ hr.2 hB mb
  have H := window_log_convex hd (by norm_num : (0:ℝ)<1/2) hm.1 (by linarith [hm.2,hr.1] : m ≤ r)
    (by linarith [hr.1]) hab (mul_pos hk hL) (mul_pos hk hR) bnd
    (translated_edge hM hT hm _ _ ⟨le_rfl,by norm_num⟩ (by norm_num) left)
    (translated_edge hM hT hm _ _ ⟨by linarith [hr.1],hr.2⟩ hr.1.ne' right)
  change _ ≤ Real.exp (θ*Real.log (k*L)+(1-θ)*Real.log (k*R)) at H
  rw [Real.log_mul hk.ne' hL.ne',Real.log_mul hk.ne' hR.ne',
    show θ*(Real.log k+Real.log L)+(1-θ)*(Real.log k+Real.log R) =
      Real.log k+(θ*Real.log L+(1-θ)*Real.log R) by ring,Real.exp_add,Real.exp_log hk] at H
  have mono := integral_remove hM hT hm
  change _ ≤ 1.00001*Real.exp (θ*Real.log L+(1-θ)*Real.log R) at H
  refine mono.trans ((mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 1.65)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

end Band2500

namespace Band2500

open Real Complex MeasureTheory
open StageTwoBand.Row28 (H)
open scoped Interval

noncomputable def leftBound (T X : ℝ) := 4.5*(leftZ T)^2*(1.773*T*(1+Real.log X)+6.285*X)+2.508*T
noncomputable def rightBound (T : ℕ) (X b : ℝ) :=
  7.539*longBound T X (T/100) b + 1.254*(12*1.01^2/(H X-H T)^2)

noncomputable def energy (T : ℕ) (X m : ℝ) :=
  ∫ t in (100:ℝ)..(T:ℝ), ‖riemannZeta ((m:ℂ)+t*I)*mollifier T X ((m:ℂ)+t*I)-1‖^2

private theorem right_density {T : ℕ} (hT : 10000 ≤ T) {X b : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hb : 0 < b) :
    Integrable (edgeDensity (mollifier T X) T (1+b/2)) ∧
      (∫ t : ℝ,edgeDensity (mollifier T X) T (1+b/2) t) ≤ rightBound T X b := by
  have right := right_gaussian hT hTX hf hb
  have win (t : ℝ) : Real.exp (-(2/(T:ℝ)^2)*(t-(T:ℝ)/2)^2) = window T 2 t := by
    unfold window; congr 1; ring
  dsimp only at right
  simp_rw [win] at right
  exact right

private theorem left_density {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) :
    Integrable (edgeDensity (mollifier T X) T (1/2)) ∧
      (∫ t : ℝ,edgeDensity (mollifier T X) T (1/2) t) ≤ leftBound T X := by
  unfold edgeDensity leftBound
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  exact left_gaussian hT hTX hlog

theorem energy_bound {T : ℕ} (hT : 10000 ≤ T) {X b m : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hlog : 3 ≤ Real.log (X/T)) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : m ∈ Set.Ico (1/2) 1) :
    let r := 1+b/2
    let θ := (r-m)/(r-1/2)
    energy T X m ≤ 1.651*Real.exp (θ*Real.log (leftBound T X)+(1-θ)*Real.log (rightBound T X b)) := by
  have tr : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have tp : 0 < (T:ℝ) := by linarith
  have xp : 1 ≤ X := by linarith
  have lg := Real.log_nonneg xp
  have hf' : ⌊(T:ℝ)⌋₊ < ⌊X⌋₊ := by simpa
  have den : 0 < H X-H T := by
    rw [← show block ⌊(T:ℝ)⌋₊ ⌊X⌋₊ = H X-H T from block_eq_harmonic (Nat.floor_mono hTX)]
    exact Finset.sum_pos (fun k hk => inv_pos.mpr (by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1))
      ⟨⌊X⌋₊,Finset.mem_Ioc.mpr ⟨hf',le_rfl⟩⟩
  have lp : 0 < leftBound T X := by unfold leftBound; positivity
  have nn : 0 ≤ longBound T X (T/100) b := sq_nonneg _
  have rp : 0 < rightBound T X b := by
    unfold rightBound
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) nn) (by positivity)
  exact energy_of_edges (M := mollifier T X) (T := (T:ℝ)) (m := m) (r := 1+b/2)
    (L := leftBound T X) (R := rightBound T X b) (mollifier_diff T X) tr hm ⟨by linarith only [hb],by linarith only [hb']⟩ lp rp
    ⟨3*Real.sqrt X,by positivity,fun _ hz => mollifier_norm hT hTX hlog hz⟩
    (left_density hT hTX hlog) (right_density hT hTX hf hb)

end Band2500

namespace Band2500

open Real Complex Finset

theorem right_separation {T : ℕ} (hT : 10000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) {s : ℂ} (hs : s.re = 2) :
    ‖riemannZeta s*mollifier T X s-1‖ ≤ 5/((T/100:ℕ):ℝ) := by
  let S := Icc 1 ⌊X⌋₊
  let u (n : ℕ) : ℂ := if n ∈ S then (bandWeight T X n:ℂ) else 0
  let μ : ℕ → ℂ := (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ))
  have qx : T/100 ≤ ⌊X⌋₊ := (Nat.div_le_self _ _).trans (Nat.le_floor hTX)
  have gap (n : ℕ) (hn : n ≤ T/100) : u n = μ n := by
    rcases n with _ | n
    · simp [u,S,μ]
    · have mem : n+1 ∈ S := mem_Icc.mpr ⟨by omega,hn.trans qx⟩
      simp [u,mem,bandWeight,hn,μ]
  have diff (n : ℕ) : ‖(u-μ) n‖ ≤ 2.5 := by
    have hμ : ‖μ n‖ ≤ 1 := by
      change ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have h : ‖u n‖ ≤ 1.5 := by
      by_cases hn : n ∈ S
      · simpa [u,hn,Real.norm_eq_abs] using bandWeight_abs hT hTX hlog hn
      · norm_num [u,hn]
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 : 1 < s.re := by rw [hs]; norm_num
  have fs : LSeriesHasSum u s (mollifier T X s) :=
    StageTwoBand.Row28.finite_dirichlet S _ s (fun n h => Nat.ne_of_gt (mem_Icc.mp h).1)
  have hsum := fs.sub (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h1).LSeriesHasSum
  have hd := StageTwoBand.Row28.series_gap hs (T/100) (by omega) u μ gap diff hsum.summable
  rw [hsum.tsum_eq] at hd
  have inv := LSeries_one_mul_Lseries_moebius h1
  rw [LSeries_one_eq_riemannZeta h1] at inv
  have hz := TernaryGoldbach.RSBounds.BacklundLowRange.norm_zeta_le_one_add_inv h1
  rw [hs] at hz
  rw [← inv,← mul_sub,norm_mul]
  exact (mul_le_mul (hz.trans (by norm_num : (1:ℝ)+1/(2-1) ≤ 2)) hd (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Band2500

namespace Band2500

open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.Explicit Complex Real Set Metric MeasureTheory Filter
open StageTwoBand.Row28 (detect entireDetector entireDetector_off_one entireDetector_diff
  horizontal_jensen translated_pair log_lift left_log rectangle_parts zeta_moment_contour_at)
open scoped Interval Topology ComplexConjugate

structure Frame where
  height : ℝ
  size : ℝ
  line : ℝ
  M : ℂ → ℂ
  high : 500000 ≤ height
  size_ge : 1 ≤ size
  line_bounds : 0.964 ≤ line ∧ line < 1
  diff : Differentiable ℂ M
  symm : ∀ s, M (conj s) = conj (M s)
  poly : ∀ {s : ℂ}, 1/2 ≤ s.re → ‖M s‖ ≤ 3*Real.sqrt size
  right_sq : ∀ {s : ℂ}, s.re = 2 → ‖riemannZeta s*M s-1‖^2 ≤ 1/(2*(height+1))

namespace Frame

variable (P₀ : Frame)

noncomputable def J (S : Finset ℂ) : ℝ :=
  ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * max (z.re-P₀.line) 0

noncomputable def raw (s : ℂ) : ℂ := detect (riemannZeta s*P₀.M s)

theorem log_regularizer {s : ℂ} (hs : s ≠ 1) (hn : P₀.raw s ≠ 0) :
    logDeriv (entireDetector P₀.M) s = logDeriv P₀.raw s + 2/(s-1) := by
  let p : ℂ → ℂ := fun v => (v-1)^2
  have hloc : entireDetector P₀.M =ᶠ[𝓝 s] p*P₀.raw := by
    filter_upwards [isOpen_ne.mem_nhds hs] with v hv using entireDetector_off_one P₀.M hv
  have dp1 : HasDerivAt (fun v : ℂ => v-1) 1 s := (hasDerivAt_id s).sub_const 1
  have dp : HasDerivAt p (2*(s-1)) s := by
    simpa [p] using! dp1.fun_pow 2
  have dw := (differentiableAt_riemannZeta hs).mul (P₀.diff s)
  have dr : DifferentiableAt ℂ P₀.raw s := dw.mul ((differentiableAt_const (2:ℂ)).sub dw)
  have pn : p s ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  rw [(logDeriv_congr_nhds hloc).eq_of_nhds, logDeriv_mul s pn hn dp.differentiableAt dr]
  rw [logDeriv_apply p s,dp.deriv]
  dsimp [p]
  field_simp [sub_ne_zero.mpr hs]
  ring

theorem regularizer_contour (z w : ℂ) (hpos : 0 < z.im) (hy : z.im ≤ w.im)
    (hbd : NoZerosOnSides P₀.raw z w)
    (hi : RectIntegrable (fun s => logDeriv P₀.raw s*(s-z)) z w) :
    rectInt (fun s => logDeriv (entireDetector P₀.M) s*(s-z)) z w =
      rectInt (fun s => logDeriv P₀.raw s*(s-z)) z w := by
  let k : ℂ → ℂ := fun s => 2/(s-1)*(s-z)
  have ay (y : ℝ) (h : y ∈ [[z.im,w.im]]) : 0 < y :=
    hpos.trans_le ((Set.uIcc_of_le hy ▸ h : y ∈ Icc z.im w.im).1)
  have hne (s : ℂ) (h : 0 < s.im) : s ≠ 1 := by intro he; simp [he] at h
  have hd : DifferentiableOn ℂ k ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
    intro s hs
    have hn := sub_ne_zero.mpr (hne s (ay s.im (mem_reProdIm.mp hs).2))
    exact (((differentiableAt_const (2:ℂ)).div ((differentiableAt_id).sub_const 1) hn).mul
      ((differentiableAt_id).sub_const z)).differentiableWithinAt
  have hk : rectInt k z w = 0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn k z w hd
  have eq (s : ℂ) (hp : 0 < s.im) (hn : P₀.raw s ≠ 0) :
      logDeriv (entireDetector P₀.M) s*(s-z) = logDeriv P₀.raw s*(s-z)+k s := by
    rw [P₀.log_regularizer (hne s hp) hn,add_mul]
  have vp (x y : ℝ) (h : 0 < y) : 0 < ((x:ℂ)+y*I).im := by simpa using h
  rw [rectInt_congr' (g := fun s => logDeriv P₀.raw s*(s-z)+k s)
    (fun x hx => eq _ (vp _ _ hpos) (hbd.1 x hx))
    (fun x hx => eq _ (vp _ _ (hpos.trans_le hy)) (hbd.2.1 x hx))
    (fun y h => eq _ (vp _ _ (ay y h)) (hbd.2.2.1 y h))
    (fun y h => eq _ (vp _ _ (ay y h)) (hbd.2.2.2 y h)),
    rectInt_add' hi (rectIntegrable_of_continuousOn hd.continuousOn),hk,add_zero]

theorem moment_from_four_edges {A B₀ C D : ℝ} (S : Finset ℂ)
    (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ P₀.height)
    {z w c : ℂ} {r : ℝ} (hr : 0 < r) (hc : entireDetector P₀.M c ≠ 0)
    (hx : z.re < w.re) (hy : z.im < w.im) (hp : 0 < z.im)
    (hz : z.re ≤ P₀.line) (hw : 1 ≤ w.re) (hb : z.im ≤ 100) (ht : P₀.height < w.im)
    (hbox : [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ ball c (r/2))
    (hbd : NoZerosOnSides P₀.raw z w)
    (hi : RectIntegrable (logDeriv P₀.raw) z w)
    (hwi : RectIntegrable (fun s => logDeriv P₀.raw s*(s-z)) z w)
    (B U R L : ℝ → ℂ)
    (db : ∀ t ∈ [[z.re,w.re]], HasDerivAt B (logDeriv P₀.raw (t+z.im*I)) t)
    (du : ∀ t ∈ [[z.re,w.re]], HasDerivAt U (logDeriv P₀.raw (t+w.im*I)) t)
    (dr : ∀ t ∈ [[z.im,w.im]], HasDerivAt R (I*logDeriv P₀.raw (w.re+t*I)) t)
    (dl : ∀ t ∈ [[z.im,w.im]], HasDerivAt L (I*logDeriv P₀.raw (z.re+t*I)) t)
    (br : B w.re = R z.im) (ur : U w.re = R w.im) (ul : U z.re = L w.im)
    (leftEdge : (∫ y in z.im..w.im, L y).re ≤ A)
    (rightEdge : -(∫ y in z.im..w.im, R y).re ≤ B₀)
    (topEdge : (∫ x in z.re..w.re, U x).im ≤ C)
    (bottomEdge : -(∫ x in z.re..w.re, B x).im ≤ D) :
    2*Real.pi*P₀.J S ≤ A+B₀+C+D := by
  have ne (x y : ℝ) (hy' : 0 < y) (h : P₀.raw (x+y*I) ≠ 0) :
      entireDetector P₀.M (x+y*I) ≠ 0 := by
    have hs : (x:ℂ)+y*I ≠ 1 := by
      intro he
      have h' := congrArg Complex.im he
      simp at h'
      linarith
    rw [entireDetector_off_one _ hs]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs)) h
  have yp (y : ℝ) (h : y ∈ [[z.im,w.im]]) : 0 < y :=
    hp.trans_le ((Set.uIcc_of_le hy.le ▸ h : y ∈ Icc z.im w.im).1)
  have bd : NoZerosOnSides (entireDetector P₀.M) z w :=
    ⟨fun x h => ne _ _ hp (hbd.1 x h),fun x h => ne _ _ (hp.trans hy) (hbd.2.1 x h),
      fun y h => ne _ _ (yp y h) (hbd.2.2.1 y h),fun y h => ne _ _ (yp y h) (hbd.2.2.2 y h)⟩
  have h := zeta_moment_contour_at P₀.diff S hS hr hc hx hy hz hw hb ht hbox bd
  rw [P₀.regularizer_contour z w hp hy.le hbd hwi,rectangle_parts z w B U R L hi db du dr dl br ur ul] at h
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,
    one_mul,zero_add] at h
  unfold J
  linarith only [h,leftEdge,rightEdge,topEdge,bottomEdge]

theorem raw_conj (s : ℂ) : P₀.raw (conj s) = conj (P₀.raw s) := by
  simp only [raw,detect,riemannZeta_conj,P₀.symm,map_mul,map_sub,map_ofNat]

noncomputable def reflection (v : ℝ) (s : ℂ) : ℂ :=
  (P₀.raw (s+v*I)+P₀.raw (s-v*I))/2

theorem reflection_real (v x : ℝ) : P₀.reflection v x = ((P₀.raw (x+v*I)).re : ℂ) := by
  have h : (x:ℂ)-v*I = conj ((x:ℂ)+v*I) := by simp [sub_eq_add_neg]
  rw [reflection,h,P₀.raw_conj,Complex.add_conj]
  push_cast
  ring

theorem raw_analytic {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ P₀.raw s := by
  have hz : AnalyticAt ℂ riemannZeta s :=
    (show DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} from
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt).analyticAt (isOpen_ne.mem_nhds hs)
  have g := hz.mul (P₀.diff.analyticAt s)
  exact g.mul (analyticAt_const.sub g)

theorem reflection_analytic {v : ℝ} (hv : 2 ≤ v) :
    AnalyticOnNhd ℂ (P₀.reflection v) (closedBall (2:ℂ) 1.5) :=
  translated_pair P₀.raw (fun _ h => P₀.raw_analytic h) hv

theorem raw_horizontal {ell v K : ℝ} (hl : 0 ≤ ell) (hu : ell ≤ 1.046)
    (hv : 2 ≤ v) (hK : 1 ≤ K) (hcenter : P₀.reflection v 2 ≠ 0)
    (hbound : ∀ u ∈ sphere (2:ℂ) 1.5, ‖P₀.reflection v u‖ ≤ K)
    (lift : ℝ → ℂ) (hcont : ContinuousOn lift (Icc 0 ell))
    (hstart : |(lift ell).im| ≤ Real.pi/2)
    (hExp : ∀ y ∈ Icc 0 ell, Complex.exp (lift y) = P₀.raw ((2+(y-ell):ℝ)+v*I)) :
    |∫ x in (0:ℝ)..ell, (lift x).im| ≤
      Real.pi*(ell+(Real.log K-Real.log ‖P₀.reflection v 2‖)/2) := by
  have he (y : ℝ) (hy : y ∈ Icc 0 ell) (hcos : Real.cos (lift y).im = 0) :
      P₀.reflection v (2+((y-ell:ℝ):ℂ)) = 0 := by
    rw [show (2:ℂ)+((y-ell:ℝ):ℂ) = ((2+(y-ell):ℝ):ℂ) by push_cast; rfl,
      P₀.reflection_real,← hExp y hy,Complex.exp_re,hcos,mul_zero,Complex.ofReal_zero]
  have cont : ContinuousOn (fun y => (lift y).im) (Icc 0 ell) :=
    Complex.continuous_im.comp_continuousOn hcont
  apply abs_le.mpr
  constructor
  · have h := horizontal_jensen hl hu (P₀.reflection_analytic hv) hcenter hK hbound
      (fun y => -(lift y).im) cont.neg (by linarith [(abs_le.mp hstart).1])
      (fun y hy h => he y hy (by simpa using h))
    rw [intervalIntegral.integral_neg] at h
    linarith
  · exact horizontal_jensen hl hu (P₀.reflection_analytic hv) hcenter hK hbound
      _ cont (abs_le.mp hstart).2 he

noncomputable def circleBound (v : ℝ) := 100*(v+5)^2*P₀.size

theorem raw_disk {s : ℂ} (hs : ‖s-2‖ ≤ 1.5) {v : ℝ} (hv : 4 ≤ |v|) :
    ‖P₀.raw (s+v*I)‖ ≤ P₀.circleBound |v| := by
  let t : ℂ := s+v*I
  have hrev := Complex.abs_re_le_norm (s-2)
  have hre : 1/2 ≤ t.re := by
    have h := (abs_le.mp (hrev.trans hs)).1
    change _ ≤ s.re-2 at h
    simpa [t] using (by linarith : 1/2 ≤ s.re)
  have hiv : ‖(v:ℂ)*I‖ = |v| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hs1 : ‖s-1‖ ≤ 2.5 := by
    have he : s-1 = (s-2)+1 := by ring
    rw [he]
    linarith [norm_add_le (s-2) (1:ℂ),norm_one (α := ℂ)]
  have ht1 : 1 ≤ ‖t-1‖ := by
    have he : (t-1)-(s-1) = (v:ℂ)*I := by dsimp [t]; ring
    have h := norm_sub_le (t-1) (s-1)
    rw [he,hiv] at h
    linarith
  have htne : t ≠ 1 := by intro h; norm_num [h] at ht1
  have ht : ‖t‖ ≤ |v|+4 := by
    have he : t = (s-2)+2+(v:ℂ)*I := by dsimp [t]; ring
    rw [he]
    have h := norm_add_le (s-2) (2:ℂ)
    rw [Complex.norm_ofNat] at h
    linarith [norm_add_le ((s-2)+2) ((v:ℂ)*I)]
  have hz := TernaryGoldbach.RSBounds.BacklundLowRange.norm_zeta_le_of_re_pos (by linarith : 0 < t.re) htne
  have hdiv1 : ‖t‖/‖t-1‖ ≤ ‖t‖ := div_le_self (norm_nonneg _) ht1
  have hdiv2 : ‖t‖/t.re ≤ 2*‖t‖ := by
    apply (div_le_iff₀ (by linarith : 0 < t.re)).mpr
    nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr hre)]
  have hζ : ‖riemannZeta t‖ ≤ 3*(|v|+4) := by linarith
  have hg := mul_le_mul hζ (P₀.poly hre) (norm_nonneg _) (by positivity)
  let g := riemannZeta t*P₀.M t
  have hg1 : ‖g‖ ≤ 9*(|v|+4)*Real.sqrt P₀.size := by
    dsimp [g]; rw [norm_mul]; linarith
  have hx : 1 ≤ Real.sqrt P₀.size := Real.one_le_sqrt.mpr P₀.size_ge
  have hg2 : ‖(2:ℂ)-g‖ ≤ 10*(|v|+5)*Real.sqrt P₀.size := by
    have h := norm_sub_le (2:ℂ) g
    rw [Complex.norm_ofNat] at h
    nlinarith [mul_nonneg (abs_nonneg v) (Real.sqrt_nonneg P₀.size)]
  have hg3 : ‖g‖ ≤ 10*(|v|+5)*Real.sqrt P₀.size := by
    nlinarith [mul_nonneg (abs_nonneg v) (Real.sqrt_nonneg P₀.size)]
  change ‖g*(2-g)‖ ≤ _
  rw [norm_mul]
  have hb := mul_le_mul hg3 hg2 (norm_nonneg _) (by positivity)
  have hx0 : 0 ≤ P₀.size := le_trans (by norm_num : (0:ℝ) ≤ 1) P₀.size_ge
  calc
    _ ≤ _ := hb
    _ = _ := by unfold circleBound; linear_combination (100*(|v|+5)^2) * Real.sq_sqrt hx0

theorem reflection_disk {v : ℝ} (hv : 4 ≤ v) {s : ℂ} (hs : s ∈ sphere (2:ℂ) 1.5) :
    ‖P₀.reflection v s‖ ≤ P₀.circleBound v := by
  have hn : ‖s-2‖ ≤ 1.5 := by simpa [dist_eq_norm] using (Metric.mem_sphere.mp hs).le
  have h1 := P₀.raw_disk hn (v := v) (by rw [abs_of_nonneg (by linarith : 0 ≤ v)]; exact hv)
  have h2 := P₀.raw_disk hn (v := -v) (by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ v)]; exact hv)
  rw [abs_of_nonneg (by linarith : 0 ≤ v)] at h1
  rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ v)] at h2
  simp only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at h2
  rw [reflection,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  linarith [norm_add_le (P₀.raw (s+v*I)) (P₀.raw (s-v*I))]

theorem left_from_mean {a b l : ℝ} (hab : a ≤ b) (hpos : 0 < a)
    (lift : ℝ → ℂ) (hc : ContinuousOn lift (Icc a b))
    (he : ∀ t ∈ Icc a b, Complex.exp (lift t) = P₀.raw ((l:ℂ)+t*I)) :
    (∫ t in a..b, lift t).re ≤
      ∫ t in a..b, ‖riemannZeta ((l:ℂ)+t*I)*P₀.M ((l:ℂ)+t*I)-1‖^2 := by
  let f := fun t : ℝ => riemannZeta ((l:ℂ)+t*I)*P₀.M ((l:ℂ)+t*I)
  have cont : ContinuousOn f (Icc a b) := by
    intro t ht
    have hn : (l:ℂ)+t*I ≠ 1 := by
      intro eq
      have h := congrArg Complex.im eq
      simp at h
      linarith [ht.1]
    have hh : Continuous (fun t : ℝ => (l:ℂ)+t*I) := by fun_prop
    exact (((differentiableAt_riemannZeta hn).continuousAt.mul (P₀.diff _).continuousAt).comp
      (f := fun t : ℝ => (l:ℂ)+t*I) hh.continuousAt).continuousWithinAt
  have ih := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hr : (∫ t in a..b, lift t).re = ∫ t in a..b, (lift t).re :=
    (Complex.reCLM.intervalIntegral_comp_comm ih).symm
  rw [hr]
  apply intervalIntegral.integral_mono_on hab ((Complex.continuous_re.comp_continuousOn hc).intervalIntegrable_of_Icc hab)
    (((cont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc hab)
  intro t ht
  have e : Real.log ‖detect (f t)‖ = (lift t).re := by
    change Real.log ‖P₀.raw ((l:ℂ)+t*I)‖ = _
    rw [← he t ht,Complex.norm_exp,Real.log_exp]
  change (lift t).re ≤ ‖f t-1‖^2
  rw [← e]
  exact left_log (f t)

theorem center_re (v : ℝ) :
    1-1/(2*(P₀.height+1)) ≤ (P₀.raw ((2:ℂ)+v*I)).re := by
  let s : ℂ := (2:ℂ)+v*I
  let w := riemannZeta s*P₀.M s
  have h := P₀.right_sq (s := s) (by simp [s])
  have eq : 1-detect w = (w-1)^2 := by unfold detect; ring
  have re := (Complex.re_le_norm (1-detect w)).trans_eq (congrArg norm eq)
  rw [Complex.sub_re,Complex.one_re,Complex.norm_pow] at re
  change ‖w-1‖^2 ≤ _ at h
  change _ ≤ (detect w).re
  linarith

theorem right_re (t : ℝ) : 0 < (P₀.raw ((2:ℂ)+t*I)).re := by
  have h : 1/(2*(P₀.height+1)) < 1 := (div_lt_one (by linarith [P₀.high])).mpr (by linarith [P₀.high])
  linarith [P₀.center_re t]

theorem right_ne (t : ℝ) : P₀.raw ((2:ℂ)+t*I) ≠ 0 := by
  intro eq
  have h := P₀.right_re t
  rw [eq] at h
  exact lt_irrefl _ h

theorem log_lower {u : ℝ} (hu : 1-1/(2*(P₀.height+1)) ≤ u) :
    -Real.log u ≤ 1/(P₀.height+1) := by
  let v := 1/(P₀.height+1)
  have vp : 0 < v := by dsimp [v]; exact one_div_pos.mpr (by linarith [P₀.high])
  have vl : v ≤ 1 := by dsimp [v]; exact (div_le_one (by linarith [P₀.high])).mpr (by linarith [P₀.high])
  have h : 1-v/2 ≤ u := by dsimp [v]; rwa [div_div, mul_comm (P₀.height+1)]
  have up : 0 < u := by linarith
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr up)
  rw [Real.log_inv] at z
  have e : u⁻¹ ≤ 1+v := by
    rw [inv_eq_one_div,div_le_iff₀ up]
    nlinarith only [h,mul_le_mul_of_nonneg_left h vp.le,mul_nonneg vp.le (sub_nonneg.mpr vl)]
  linarith

noncomputable def side (v : ℝ) :=
  Real.pi*(1.046+(6+2*Real.log (v+5)+Real.log P₀.size)/2)

theorem horizontal_actual {ell v : ℝ} (hl : 0 ≤ ell) (hu : ell ≤ 1.046)
    (hv : 4 ≤ v) (lift : ℝ → ℂ) (hcont : ContinuousOn lift (Icc 0 ell))
    (hstart : |(lift ell).im| ≤ Real.pi/2)
    (hExp : ∀ y ∈ Icc 0 ell, Complex.exp (lift y) = P₀.raw ((2+(y-ell):ℝ)+v*I)) :
    |∫ x in (0:ℝ)..ell, (lift x).im| ≤ P₀.side v := by
  have re := P₀.center_re v
  have hr : 1-1/(2*(P₀.height+1)) ≤ ‖P₀.reflection v 2‖ := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,P₀.reflection_real,Complex.norm_real,Real.norm_eq_abs]
    exact re.trans (le_abs_self _)
  have hc : P₀.reflection v 2 ≠ 0 := by
    intro eq
    rw [eq,norm_zero] at hr
    have hi : 1/(2*(P₀.height+1)) < 1 := (div_lt_one (by linarith [P₀.high])).mpr (by linarith [P₀.high])
    linarith
  have hK : 1 ≤ P₀.circleBound v := by
    have h9 : 1 ≤ (v+5)^2 := by nlinarith [sq_nonneg v]
    change 1 ≤ 100*(v+5)^2*P₀.size
    nlinarith [mul_le_mul h9 P₀.size_ge (by norm_num) (sq_nonneg (v+5))]
  have h := P₀.raw_horizontal hl hu (by linarith) hK hc
    (fun _ hs => P₀.reflection_disk hv hs) lift hcont hstart hExp
  have v5 : 0 < v+5 := by linarith
  have xp : 0 < P₀.size := by linarith [P₀.size_ge]
  have l100 : Real.log 100 ≤ 5 := by
    rw [show (100:ℝ) = 10^2 by norm_num,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have vl : 1/(P₀.height+1) ≤ 1 := (div_le_one (by linarith [P₀.high])).mpr (by linarith [P₀.high])
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  rw [circleBound,Real.log_mul (by positivity) xp.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  linarith [P₀.log_lower hr]
theorem horizontal_lift {l v : ℝ} (hl : l ≤ 2) (hu : 2-l ≤ 1.046)
    (hv : 4 ≤ v) (F : ℝ → ℂ) (hc : ContinuousOn F (Icc l 2))
    (hstart : |(F 2).im| ≤ Real.pi/2)
    (he : ∀ x ∈ Icc l 2, Complex.exp (F x) = P₀.raw ((x:ℂ)+v*I)) :
    |(∫ x in l..2, F x).im| ≤ P₀.side v := by
  have hm : MapsTo (fun y : ℝ => l+y) (Icc 0 (2-l)) (Icc l 2) :=
    fun _ hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hc' := hc.comp (continuous_const.add continuous_id).continuousOn hm
  have h := P₀.horizontal_actual (sub_nonneg.mpr hl) hu hv (fun y => F (l+y)) hc'
    (by rwa [show l+(2-l) = 2 by ring]) (by
      intro y hy
      rw [he _ (hm hy),show 2+(y-(2-l))=l+y by ring])
  have eq := intervalIntegral.integral_comp_add_left (fun x : ℝ => (F x).im) (a := 0) (b := 2-l) l
  rw [add_zero,show l+(2-l) = 2 by ring] at eq
  have ih := hc.intervalIntegrable_of_Icc (μ := volume) hl
  have ei : (∫ x in l..2, F x).im = ∫ x in l..2, (F x).im :=
    (Complex.imCLM.intervalIntegral_comp_comm ih).symm
  rw [ei,← eq]
  exact h


theorem side_mono {u v : ℝ} (hu : 4 ≤ u) (h : u ≤ v) : P₀.side u ≤ P₀.side v := by
  unfold side
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith [Real.log_le_log (by linarith : 0 < u+5) (by linarith : u+5 ≤ v+5)]

theorem right_from_lift {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ P₀.height+1)
    (R : ℝ → ℂ) (hc : ContinuousOn R (Icc a b))
    (he : ∀ t ∈ Icc a b, Complex.exp (R t) = P₀.raw ((2:ℂ)+t*I)) :
    -(∫ t in a..b, R t).re ≤ 1 := by
  have ih := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have er : (∫ t in a..b, R t).re = ∫ t in a..b, (R t).re := (Complex.reCLM.intervalIntegral_comp_comm ih).symm
  rw [er]
  rw [← intervalIntegral.integral_neg]
  calc
    _ ≤ ∫ _ in a..b, 1/(P₀.height+1) := by
      apply intervalIntegral.integral_mono_on hab
        ((Complex.continuous_re.comp_continuousOn hc).neg.intervalIntegrable_of_Icc hab) intervalIntegrable_const
      intro t ht
      have hl := P₀.log_lower ((P₀.center_re t).trans (Complex.re_le_norm _))
      rwa [← he t ht,Complex.norm_exp,Real.log_exp] at hl
    _ ≤ 1 := by
      rw [intervalIntegral.integral_const,smul_eq_mul,← mul_div_assoc,mul_one,div_le_one (by linarith [P₀.high])]
      linarith

theorem moment_of_left_mean {A : ℝ} (S : Finset ℂ)
    (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ P₀.height)
    {z w c : ℂ} {r : ℝ} (hr : 0 < r) (hc : entireDetector P₀.M c ≠ 0)
    (hx : z.re < w.re) (hy : z.im < w.im) (hp : 4 ≤ z.im)
    (hz : z.re ≤ P₀.line) (hw : w.re = 2) (width : 2-z.re ≤ 1.046)
    (hb : z.im ≤ 100) (ht : P₀.height < w.im) (ht' : w.im ≤ P₀.height+1)
    (hbox : [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ ball c (r/2))
    (hbd : NoZerosOnSides P₀.raw z w)
    (hi : RectIntegrable (logDeriv P₀.raw) z w)
    (hwi : RectIntegrable (fun s => logDeriv P₀.raw s*(s-z)) z w)
    (B U R L : ℝ → ℂ)
    (db : ∀ t ∈ [[z.re,w.re]], HasDerivAt B (logDeriv P₀.raw (t+z.im*I)) t)
    (du : ∀ t ∈ [[z.re,w.re]], HasDerivAt U (logDeriv P₀.raw (t+w.im*I)) t)
    (dr : ∀ t ∈ [[z.im,w.im]], HasDerivAt R (I*logDeriv P₀.raw (w.re+t*I)) t)
    (dl : ∀ t ∈ [[z.im,w.im]], HasDerivAt L (I*logDeriv P₀.raw (z.re+t*I)) t)
    (br : B w.re = R z.im) (ur : U w.re = R w.im) (ul : U z.re = L w.im)
    (eb : ∀ t ∈ Icc z.re w.re, Complex.exp (B t) = P₀.raw (t+z.im*I))
    (eu : ∀ t ∈ Icc z.re w.re, Complex.exp (U t) = P₀.raw (t+w.im*I))
    (er : ∀ t ∈ Icc z.im w.im, Complex.exp (R t) = P₀.raw (w.re+t*I))
    (el : ∀ t ∈ Icc z.im w.im, Complex.exp (L t) = P₀.raw (z.re+t*I))
    (ab : |(B w.re).im| ≤ Real.pi/2) (au : |(U w.re).im| ≤ Real.pi/2)
    (mean : (∫ t in z.im..w.im, ‖riemannZeta (z.re+t*I)*P₀.M (z.re+t*I)-1‖^2) ≤ A) :
    2*Real.pi*P₀.J S ≤ A+1+P₀.side (P₀.height+1)+P₀.side 100 := by
  have CB : ContinuousOn B (Icc z.re w.re) := fun t h =>
    (db t (Set.uIcc_of_le hx.le ▸ h)).continuousAt.continuousWithinAt
  have CU : ContinuousOn U (Icc z.re w.re) := fun t h =>
    (du t (Set.uIcc_of_le hx.le ▸ h)).continuousAt.continuousWithinAt
  have CR : ContinuousOn R (Icc z.im w.im) := fun t h =>
    (dr t (Set.uIcc_of_le hy.le ▸ h)).continuousAt.continuousWithinAt
  have CL : ContinuousOn L (Icc z.im w.im) := fun t h =>
    (dl t (Set.uIcc_of_le hy.le ▸ h)).continuousAt.continuousWithinAt
  apply P₀.moment_from_four_edges S hS hr hc hx hy (by linarith) hz (by rw [hw]; norm_num) hb ht
    hbox hbd hi hwi B U R L db du dr dl br ur ul
  · exact (P₀.left_from_mean hy.le (by linarith) L CL el).trans mean
  · exact P₀.right_from_lift hy.le (by linarith) ht' R CR (by simpa only [hw,Complex.ofReal_ofNat] using er)
  · rw [hw] at CU au eu ⊢
    exact (le_abs_self _).trans ((P₀.horizontal_lift (hw ▸ hx.le) width (hp.trans hy.le) U CU au eu).trans (P₀.side_mono (hp.trans hy.le) ht'))
  · rw [hw] at CB ab eb ⊢
    exact (neg_le_abs _).trans ((P₀.horizontal_lift (hw ▸ hx.le) width hp B CB ab eb).trans (P₀.side_mono hp hb))

theorem detector_two : entireDetector P₀.M 2 ≠ 0 := by
  have hr : P₀.raw 2 ≠ 0 := by simpa using P₀.right_ne 0
  rw [entireDetector_off_one _ (by norm_num : (2:ℂ) ≠ 1)]
  exact mul_ne_zero (by norm_num) hr

theorem in_ball {s : ℂ} (hx : s.re ∈ Icc 0 2) (hy : s.im ∈ Icc 0 (P₀.height+1)) :
    s ∈ ball (2:ℂ) ((4*P₀.height)/2) := by
  rw [mem_ball,dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (s-2)
  change ‖s-2‖ ≤ |s.re-2|+|s.im-0| at h
  rw [abs_of_nonpos (by linarith [hx.2]), sub_zero,abs_of_nonneg hy.1] at h
  linarith [hx.1,hy.2,(by linarith [P₀.high] : 4 < P₀.height)]

theorem enclosing {e : ℝ} (he : 0 < e) (he' : e ≤ 0.01) :
    ∃ l ∈ Ioo (P₀.line-e) P₀.line, ∃ a ∈ Ioo (100-e) 100, ∃ b ∈ Ioo P₀.height (P₀.height+e),
      NoZerosOnSides P₀.raw ⟨l,a⟩ ⟨2,b⟩ ∧
      ([[l,2]] ×ℂ [[a,b]]) ⊆ ball (2:ℂ) ((4*P₀.height)/2) := by
  classical
  let F := entireDetector P₀.M
  let Z := (divB_finite F 2 (4*P₀.height)).toFinset
  have covers (x y : ℝ) (hx : x ∈ Icc 0 2) (hy : y ∈ Icc 4 (P₀.height+1))
      (h : P₀.raw (x+y*I) = 0) : (x+y*I : ℂ) ∈ Z := by
    let s : ℂ := x+y*I
    have rx : s.re = x := by simp [s]
    have iy : s.im = y := by simp [s]
    have hn : s ≠ 1 := by intro eq; rw [eq] at iy; norm_num at iy; linarith [hy.1]
    have hF : F s = 0 := by
      rw [show F s = (s-1)^2*P₀.raw s from entireDetector_off_one _ hn,h,mul_zero]
    have hball := P₀.in_ball (s := s) (rx ▸ hx) (iy ▸ ⟨by linarith [hy.1],hy.2⟩)
    have hcl : s ∈ closedBall 2 (4*P₀.height) := ball_subset_closedBall
      ((ball_subset_ball (by linarith [P₀.high] : (4*P₀.height)/2 ≤ 4*P₀.height)) hball)
    have hd := TernaryGoldbach.RSBounds.BacklundPairedJensen.divisor_at_zero_ge_one
      (by linarith [P₀.high] : 0 ≤ 4*P₀.height)
      (show AnalyticOnNhd ℂ F (closedBall 2 (4*P₀.height)) from fun z _ => (entireDetector_diff P₀.diff).analyticAt z)
      P₀.detector_two hcl hF
    change s ∈ (divB_finite F 2 (4*P₀.height)).toFinset
    rw [Set.Finite.mem_toFinset,Function.mem_support]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℤ)<1) hd)
  obtain ⟨l,hl,hxl⟩ := (Set.Ioo_infinite (by linarith : P₀.line-e < P₀.line)).exists_notMem_finset (Z.image Complex.re)
  obtain ⟨a,ha,hya⟩ := (Set.Ioo_infinite (by linarith : 100-e < 100)).exists_notMem_finset (Z.image Complex.im)
  obtain ⟨b,hb,hyb⟩ := (Set.Ioo_infinite (by linarith : P₀.height < P₀.height+e)).exists_notMem_finset (Z.image Complex.im)
  have lx : 0 ≤ l := by linarith [hl.1,P₀.line_bounds.1]
  have ux : l ≤ 2 := by linarith [hl.2,P₀.line_bounds.2]
  have ay : 4 ≤ a := by linarith [ha.1]
  have ab : a ≤ b := by linarith [ha.2,hb.1,(by linarith [P₀.high] : 100 < P₀.height)]
  have by' : b ≤ P₀.height+1 := by linarith [hb.2]
  have dx {x : ℝ} (h : x ∈ [[l,2]]) : x ∈ Icc 0 2 :=
    let h' : x ∈ Icc l 2 := Set.uIcc_of_le ux ▸ h
    ⟨lx.trans h'.1,h'.2⟩
  have dy {y : ℝ} (h : y ∈ [[a,b]]) : y ∈ Icc 4 (P₀.height+1) :=
    let h' : y ∈ Icc a b := Set.uIcc_of_le ab ▸ h
    ⟨ay.trans h'.1,h'.2.trans by'⟩
  have HH (x y : ℝ) (hx : x ∈ Icc 0 2) (hy : y ∈ Icc 4 (P₀.height+1)) (hne : y ∉ Z.image Complex.im) :
      P₀.raw (x+y*I) ≠ 0 := fun h => hne (Finset.mem_image.mpr ⟨_,covers x y hx hy h,by simp⟩)
  refine ⟨l,hl,a,ha,b,hb,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun x hx => HH x a (dx hx) ⟨ay,ab.trans by'⟩ hya
  · exact fun x hx => HH x b (dx hx) ⟨ay.trans ab,by'⟩ hyb
  · exact fun y _ => P₀.right_ne y
  · exact fun y hy h => hxl (Finset.mem_image.mpr ⟨_,covers l y ⟨lx,ux⟩ (dy hy) h,by simp⟩)
  · intro s hs
    obtain ⟨hx,hy⟩ := mem_reProdIm.mp hs
    exact P₀.in_ball (dx hx) ⟨by linarith [(dy hy).1],(dy hy).2⟩

theorem path_data (p : ℂ → ℂ) (v : ℂ) {a b : ℝ}
    (dp : ∀ t, HasDerivAt p v t) (hne : ∀ t ∈ Icc a b, p t ≠ 1)
    (hraw : ∀ t ∈ Icc a b, P₀.raw (p t) ≠ 0) :
    ContinuousOn (fun t : ℝ => v*logDeriv P₀.raw (p t)) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivAt (fun u : ℝ => P₀.raw (p u)) (P₀.raw (p t)*(v*logDeriv P₀.raw (p t))) t := by
  constructor
  · intro t ht
    have hp := (dp t).continuousAt
    have ha := P₀.raw_analytic (hne t ht)
    have hg : ContinuousAt (logDeriv P₀.raw) (p t) :=
      ha.deriv.continuousAt.div ha.continuousAt (hraw t ht)
    exact ((continuousAt_const.mul (hg.comp (f := p) hp)).comp
      (f := fun t : ℝ => (t:ℂ)) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · intro t ht
    have hp := ((P₀.raw_analytic (hne t ht)).differentiableAt.hasDerivAt.comp (t:ℂ) (dp t)).comp_ofReal
    apply hp.congr_deriv
    rw [logDeriv_apply]
    field_simp [hraw t ht]

theorem horizontal_data {l r v : ℝ} (hv : 0 < v)
    (hn : ∀ t ∈ Icc l r, P₀.raw (t+v*I) ≠ 0) :
    ContinuousOn (fun t : ℝ => logDeriv P₀.raw (t+v*I)) (Icc l r) ∧
    ∀ t ∈ Icc l r, HasDerivAt (fun u : ℝ => P₀.raw (u+v*I)) (P₀.raw (t+v*I)*logDeriv P₀.raw (t+v*I)) t := by
  have ne (t : ℝ) (_ : t ∈ Icc l r) : (t:ℂ)+v*I ≠ 1 := by
    intro he
    have h := congrArg Complex.im he
    simp at h
    linarith
  have hp (z : ℂ) : HasDerivAt (fun w : ℂ => w+v*I) 1 z := (hasDerivAt_id z).add_const _
  simpa only [one_mul] using P₀.path_data (fun z : ℂ => z+v*I) 1 hp ne hn

theorem vertical_data {a b x : ℝ} (ha : 0 < a)
    (hn : ∀ t ∈ Icc a b, P₀.raw (x+t*I) ≠ 0) :
    ContinuousOn (fun t : ℝ => I*logDeriv P₀.raw (x+t*I)) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivAt (fun u : ℝ => P₀.raw (x+u*I)) (P₀.raw (x+t*I)*(I*logDeriv P₀.raw (x+t*I))) t := by
  apply P₀.path_data (fun z : ℂ => x+z*I) I (fun z => by
    simpa only [one_mul,id_eq] using! ((hasDerivAt_id z).mul_const I).const_add (x:ℂ)) _ hn
  intro t ht he
  have h := congrArg Complex.im he
  simp at h
  linarith [ht.1]

theorem path_int {a b : ℝ} (hab : a ≤ b) (p : ℝ → ℂ) (z : ℂ) (hp : Continuous p)
    (hn : ∀ t ∈ Icc a b, p t ≠ 1) (hf : ∀ t ∈ Icc a b, P₀.raw (p t) ≠ 0) :
    IntervalIntegrable (fun t => logDeriv P₀.raw (p t)) volume a b ∧
    IntervalIntegrable (fun t => logDeriv P₀.raw (p t)*(p t-z)) volume a b := by
  have h : ContinuousOn (fun t => logDeriv P₀.raw (p t)) (Icc a b) := by
    intro t ht
    have ha := P₀.raw_analytic (hn t ht)
    have hv : ContinuousAt (logDeriv P₀.raw) (p t) := ha.deriv.continuousAt.div ha.continuousAt (hf t ht)
    exact (hv.comp (f := p) hp.continuousAt).continuousWithinAt
  exact ⟨h.intervalIntegrable_of_Icc hab,(h.mul (hp.continuousOn.sub continuousOn_const)).intervalIntegrable_of_Icc hab⟩

theorem row_on_box {A : ℝ} (S : Finset ℂ)
    (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ P₀.height)
    (l a b : ℝ) (hl : l < 2) (hab : a < b) (hL : l ≤ P₀.line) (width : 2-l ≤ 1.046)
    (ha : 4 ≤ a) (ha' : a ≤ 100) (hb : P₀.height < b) (hb' : b ≤ P₀.height+1)
    (bd : NoZerosOnSides P₀.raw ⟨l,a⟩ ⟨2,b⟩)
    (box : ([[l,2]] ×ℂ [[a,b]]) ⊆ ball (2:ℂ) ((4*P₀.height)/2))
    (mean : (∫ t in a..b, ‖riemannZeta ((l:ℂ)+t*I)*P₀.M ((l:ℂ)+t*I)-1‖^2) ≤ A) :
    2*Real.pi*P₀.J S ≤ A+1+P₀.side (P₀.height+1)+P₀.side 100 := by
  have d := bd
  change (∀ x ∈ [[l,2]], _) ∧ (∀ x ∈ [[l,2]], _) ∧ (∀ y ∈ [[a,b]], _) ∧ (∀ y ∈ [[a,b]], _) at d
  rw [Set.uIcc_of_le hl.le,Set.uIcc_of_le hab.le] at d
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  let R := fun t : ℝ => Complex.log (P₀.raw ((2:ℂ)+t*I))
  have rh := P₀.vertical_data (x := 2) (b := b) ha0 (fun y _ => P₀.right_ne y)
  have dr (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt R (I*logDeriv P₀.raw ((2:ℂ)+t*I)) t := by
    have dh := (rh.2 t ht).clog_real (Or.inl (P₀.right_re t))
    simp only [Complex.ofReal_ofNat] at dh
    rw [mul_comm (P₀.raw _) _,mul_div_cancel_right₀ _ (P₀.right_ne t)] at dh
    exact dh
  have er (t : ℝ) : Complex.exp (R t) = P₀.raw ((2:ℂ)+t*I) := Complex.exp_log (P₀.right_ne t)
  have ar (t : ℝ) : |(R t).im| ≤ Real.pi/2 := by
    rw [show (R t).im = (P₀.raw ((2:ℂ)+t*I)).arg from Complex.log_im _]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (P₀.right_re t).le
  have BH := P₀.horizontal_data ha0 d.1
  have UH := P₀.horizontal_data hb0 d.2.1
  have LH := P₀.vertical_data ha0 d.2.2.2
  obtain ⟨B,br,db,eb⟩ := log_lift hl.le (right_mem_Icc.mpr hl.le) _ _ BH.1 BH.2 (R a) (er a)
  obtain ⟨U,ur,du,eu⟩ := log_lift hl.le (right_mem_Icc.mpr hl.le) _ _ UH.1 UH.2 (R b) (er b)
  obtain ⟨L,ul,dl,el⟩ := log_lift hab.le (right_mem_Icc.mpr hab.le) _ _ LH.1 LH.2 (U l) (eu l (left_mem_Icc.mpr hl.le))
  have hn (x y : ℝ) (hy : 0 < y) : (x:ℂ)+y*I ≠ 1 := by
    intro eq
    have k := congrArg Complex.im eq
    simp at k
    linarith
  let z : ℂ := ⟨l,a⟩
  have bi := P₀.path_int hl.le (fun x : ℝ => (x:ℂ)+a*I) z (by fun_prop) (fun x _ => hn x a ha0) d.1
  have ui := P₀.path_int hl.le (fun x : ℝ => (x:ℂ)+b*I) z (by fun_prop) (fun x _ => hn x b hb0) d.2.1
  have ri := P₀.path_int hab.le (fun y : ℝ => (2:ℂ)+y*I) z (by fun_prop)
    (fun y h => hn 2 y (ha0.trans_le h.1)) (fun t _ => P₀.right_ne t)
  have li := P₀.path_int hab.le (fun y : ℝ => (l:ℂ)+y*I) z (by fun_prop)
    (fun y h => hn l y (ha0.trans_le h.1)) d.2.2.2
  apply P₀.moment_of_left_mean S hS (z := z) (w := ⟨2,b⟩) (by linarith [P₀.high]) P₀.detector_two hl hab ha hL rfl width ha' hb hb' box bd
    ⟨bi.1,ui.1,ri.1,li.1⟩ ⟨bi.2,ui.2,ri.2,li.2⟩ B U R L
  · exact fun t h => db t (Set.uIcc_of_le hl.le ▸ h)
  · exact fun t h => du t (Set.uIcc_of_le hl.le ▸ h)
  · exact fun t h => dr t (Set.uIcc_of_le hab.le ▸ h)
  · exact fun t h => dl t (Set.uIcc_of_le hab.le ▸ h)
  · exact br
  · exact ur
  · exact ul.symm
  · exact eb
  · exact eu
  · exact fun t _ => er t
  · exact el
  · simpa only [br] using ar a
  · simpa only [ur] using ar b
  · exact mean

noncomputable def boxEnergy (l a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖riemannZeta ((l:ℂ)+t*I)*P₀.M ((l:ℂ)+t*I)-1‖^2

theorem moment_of_energy (S : Finset ℂ)
    (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ P₀.height)
    {A : ℝ} (mean : P₀.boxEnergy P₀.line 100 P₀.height < A) :
    2*Real.pi*P₀.J S ≤ A+1+P₀.side (P₀.height+1)+P₀.side 100 := by
  let k (x t : ℝ) : ℂ := (x:ℂ)+(max 4 t : ℝ)*I
  let g (x t : ℝ) : ℝ := ‖riemannZeta (k x t)*P₀.M (k x t)-1‖^2
  have hk : Continuous k.uncurry := by unfold Function.uncurry k; fun_prop
  have hn (p : ℝ × ℝ) : k.uncurry p ≠ 1 := by
    intro eq
    have h := congrArg Complex.im eq
    simp [Function.uncurry,k] at h
    linarith [le_max_left (4:ℝ) p.2]
  have cg : Continuous g.uncurry := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := ((differentiableAt_riemannZeta (hn p)).continuousAt.mul
      (P₀.diff _).continuousAt).comp (f := k.uncurry) hk.continuousAt
    exact (h.sub continuousAt_const).norm.pow 2
  let P (p : ℝ × ℝ) := ∫ t in (0:ℝ)..p.2, g p.1 t
  have cp : Continuous P := intervalIntegral.continuous_parametric_primitive_of_continuous cg
  let E (p : ℝ × ℝ × ℝ) := P (p.1,p.2.2) - P (p.1,p.2.1)
  have cE : Continuous E := (cp.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
    (cp.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have agree (l a b : ℝ) (ha : 4 ≤ a) (hab : a ≤ b) : E (l,a,b) = P₀.boxEnergy l a b := by
    have gc : Continuous (g l) :=
      cg.comp (f := fun t : ℝ => (l,t)) (continuous_const.prodMk continuous_id)
    unfold E P boxEnergy
    rw [intervalIntegral.integral_interval_sub_left (gc.intervalIntegrable 0 b) (gc.intervalIntegrable 0 a)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := Set.uIcc_of_le hab ▸ ht
    simp only [g,k,max_eq_right (ha.trans ht'.1)]
  have hh : (P₀.line,100,P₀.height) ∈ E ⁻¹' Iio A := by
    change E (P₀.line,100,P₀.height) < A
    rwa [agree P₀.line 100 P₀.height (by norm_num) (by linarith [P₀.high])]
  obtain ⟨eps,he,hin⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage cE) _ hh
  let e := min eps 0.01
  have he0 : 0 < e := lt_min he (by norm_num)
  have he1 : e ≤ 0.01 := min_le_right .. 
  obtain ⟨l,hl,a,ha,b,hb,bd,box⟩ := P₀.enclosing he0 he1
  have near : (l,a,b) ∈ ball (P₀.line,100,P₀.height) eps := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    change max |l-P₀.line| (max |a-100| |b-P₀.height|) < eps
    have heps : e ≤ eps := min_le_left ..
    exact max_lt (abs_lt.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩)
      (max_lt (abs_lt.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩)
        (abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩))
  have em : E (l,a,b) < A := hin near
  have ha4 : 4 ≤ a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2,hb.1,(by linarith [P₀.high] : 100 < P₀.height)]
  rw [agree l a b ha4 hab.le] at em
  exact P₀.row_on_box S hS l a b (by linarith [hl.2,P₀.line_bounds.2]) hab hl.2.le
    (by linarith [hl.1,P₀.line_bounds.1]) ha4 ha.2.le hb.1 (by linarith [hb.2]) bd box em.le

theorem edge_allowance (hx : Real.log P₀.size ≤ 1.5*Real.log P₀.height) :
    1+P₀.side (P₀.height+1)+P₀.side 100 ≤ 8*Real.log P₀.height+60 := by
  have ht : 1 ≤ P₀.height := by linarith [P₀.high]
  have tp : 0 < P₀.height := by linarith
  have logt := Real.log_nonneg ht
  have logsize := Real.log_nonneg P₀.size_ge
  have small : Real.log 105 ≤ 6 := by
    have z := Real.log_le_log (by norm_num : (0:ℝ) < 105) (by norm_num : (105:ℝ) ≤ 2^7)
    rw [Real.log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith [Real.log_two_lt_d9]
  have large : Real.log (P₀.height+1+5) ≤ Real.log P₀.height+1 := by
    have z := Real.log_le_log (by linarith : 0 < P₀.height+1+5) (by linarith [P₀.high] : P₀.height+1+5 ≤ 2*P₀.height)
    rw [Real.log_mul (by norm_num) tp.ne'] at z
    linarith [Real.log_two_lt_d9]
  have side_ub (v : ℝ) (hv : 4 ≤ v) :
      P₀.side v ≤ 3.142*(1.046+(6+2*Real.log (v+5)+Real.log P₀.size)/2) := by
    apply mul_le_mul_of_nonneg_right (le_trans Real.pi_lt_d4.le (by norm_num))
    linarith [Real.log_nonneg (by linarith : 1 ≤ v+5)]
  have bot := side_ub 100 (by norm_num)
  norm_num only [show (100:ℝ)+5=105 by norm_num] at bot
  have top := side_ub (P₀.height+1) (by linarith [P₀.high])
  linarith

end Frame

open StageTwoBand.Row28 (H)

theorem mollifier_conj (T : ℕ) (X : ℝ) (s : ℂ) :
    mollifier T X (conj s) = conj (mollifier T X s) := by
  unfold mollifier
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]

theorem separation_sq {T : ℕ} (hT : 515000 ≤ T) {X : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) {s : ℂ} (hs : s.re = 2) :
    ‖riemannZeta s*mollifier T X s-1‖^2 ≤ 1/(2*((T:ℝ)+1)) := by
  have tr : (515000:ℝ) ≤ T := by exact_mod_cast hT
  have div : T ≤ 101*(T/100) := by omega
  have dr : (T:ℝ) ≤ 101*((T/100:ℕ):ℝ) := by exact_mod_cast div
  have qp : (0:ℝ) < ((T/100:ℕ):ℝ) := by linarith
  have tp : 0 < (T:ℝ) := by linarith
  have sq := pow_le_pow_left₀ (norm_nonneg _) (right_separation (by omega : 10000 ≤ T) hTX hlog hs) 2
  apply sq.trans
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos qp) (by linarith)]
  have sqT := pow_le_pow_left₀ tp.le dr 2
  nlinarith only [sqT,mul_nonneg (sub_nonneg.mpr tr) tp.le,tr]

noncomputable def actualFrame {T : ℕ} (hT : 515000 ≤ T) {X m : ℝ} (hTX : (T:ℝ) ≤ X)
    (hlog : 3 ≤ Real.log (X/T)) (hm : 0.964 ≤ m ∧ m < 1) : Frame where
  height := T
  size := X
  line := m
  M := mollifier T X
  high := by exact_mod_cast (by omega : 500000 ≤ T)
  size_ge := (show (1:ℝ) ≤ T by exact_mod_cast (by omega : 1 ≤ T)).trans hTX
  line_bounds := hm
  diff := mollifier_diff T X
  symm := mollifier_conj T X
  poly := mollifier_norm (by omega) hTX hlog
  right_sq := separation_sq hT hTX hlog

noncomputable def energyCap (T : ℕ) (X m b : ℝ) :=
  let r := 1+b/2
  let θ := (r-m)/(r-1/2)
  1.651*Real.exp (θ*Real.log (leftBound T X)+(1-θ)*Real.log (rightBound T X b))

theorem littlewood_moment {T : ℕ} (hT : 515000 ≤ T) {X m b : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hlog : 3 ≤ Real.log (X/T))
    (hsize : Real.log X ≤ 1.5*Real.log T) (hm : 0.964 ≤ m ∧ m < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (S : Finset ℂ) (hS : ∀ u ∈ S, u.re < 1 ∧ 100 < u.im ∧ u.im ≤ (T:ℝ)) :
    (∑ u ∈ S,(analyticOrderNatAt riemannZeta u:ℝ)*max (u.re-m) 0) ≤
      (energyCap T X m b+8*Real.log T+60)/6.28 := by
  let P := actualFrame hT hTX hlog hm
  have he : P.boxEnergy m 100 T ≤ energyCap T X m b :=
    energy_bound (by omega) hTX hf hlog hb hb' ⟨by linarith [hm.1],hm.2⟩
  have budget := P.edge_allowance hsize
  change 1+P.side (P.height+1)+P.side 100 ≤ 8*Real.log T+60 at budget
  have moment : 2*Real.pi*P.J S ≤ energyCap T X m b+8*Real.log T+60 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have mean : P.boxEnergy P.line 100 P.height < energyCap T X m b+ε := lt_of_le_of_lt he (lt_add_of_pos_right _ hε)
    have h := P.moment_of_energy S hS mean
    linarith only [h,budget]
  have pos : 0 ≤ P.J S := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  change P.J S ≤ _
  rw [le_div_iff₀ (by norm_num)]
  nlinarith only [moment,mul_nonneg (sub_nonneg.mpr Real.pi_gt_d2.le) pos]

theorem actual_zero_moment {T : ℕ} (hT : 515000 ≤ T) {X m b : ℝ} (hTX : (T:ℝ) ≤ X)
    (hf : T < ⌊X⌋₊) (hlog : 3 ≤ Real.log (X/T)) (hsize : Real.log X ≤ 1.5*Real.log T)
    (hm : 0.964 ≤ m ∧ m < 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ S : Finset ℂ,
      (∀ u, u ∈ S ↔ 0 < u.re ∧ u.re < 1 ∧ 1000 < u.im ∧ u.im ≤ (T:ℝ) ∧ riemannZeta u = 0) ∧
      (∑ u ∈ S,(analyticOrderNatAt riemannZeta u:ℝ)*max (u.re-m) 0) ≤
        (energyCap T X m b+8*Real.log T+60)/6.28 := by
  obtain ⟨S,hS,_⟩ := ThetaTail.shell_count (by norm_num : (3:ℝ) ≤ 1000)
    (show (1000:ℝ) ≤ T by exact_mod_cast (by omega : 1000 ≤ T))
  refine ⟨S,hS,littlewood_moment hT hTX hf hlog hsize hm hb hb' S ?_⟩
  intro u hu
  obtain ⟨_,hx,ha,hb,_⟩ := (hS u).mp hu
  exact ⟨hx,by linarith,hb⟩

end Band2500


namespace Band2500.Cert

open Real

def scale : ℕ := 10^65

-- Store each enclosure endpoint in units of 10 to the power minus 65.
-- One square requires one integer product and one Euclidean division.
def units (a : ℤ) : ℚ := (a:ℚ)/scale

def ticks (upper : Bool) : ℕ → ℤ → ℤ
  | 0,a => a
  | n+1,a => ticks upper n (if upper then - (-(a*a)/(scale:ℤ)) else a*a/(scale:ℤ))

private theorem scale_pos : (0:ℤ) < scale := by norm_num [scale]

private theorem step_lower (a : ℤ) :
    (units (a*a/(scale:ℤ)):ℝ) ≤ (units a:ℝ)^2 := by
  have h := Int.ediv_mul_le (a*a) scale_pos.ne'
  unfold units
  push_cast
  have hp : (0:ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : ((a*a/(scale:ℤ):ℤ):ℝ)*(scale:ℝ) ≤ (a:ℝ)*(a:ℝ) := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) scale)]

private theorem step_upper (a : ℤ) :
    (units a:ℝ)^2 ≤ (units (- (-(a*a)/(scale:ℤ))):ℝ) := by
  have h := Int.ediv_mul_le (-(a*a)) scale_pos.ne'
  unfold units
  push_cast
  have hp : (0:ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : ((-(a*a)/(scale:ℤ):ℤ):ℝ)*(scale:ℝ) ≤ -((a:ℝ)*(a:ℝ)) := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) scale)]

private theorem ticks_lower (n : ℕ) (a : ℤ) {x : ℝ} (ha : 0 ≤ a) (h : (units a:ℝ) ≤ x) :
    (units (ticks false n a):ℝ) ≤ x^(2^n) := by
  induction n generalizing a x with
  | zero => simpa [ticks] using h
  | succ n ih =>
    rw [ticks,pow_succ,pow_mul']
    apply ih _ (Int.ediv_nonneg (mul_self_nonneg _) scale_pos.le)
    exact (step_lower a).trans (pow_le_pow_left₀ (by unfold units; push_cast; positivity) h 2)

private theorem ticks_upper (n : ℕ) (a : ℤ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (units a:ℝ)) :
    x^(2^n) ≤ (units (ticks true n a):ℝ) := by
  induction n generalizing a x with
  | zero => simpa [ticks] using h
  | succ n ih =>
    rw [ticks,pow_succ,pow_mul']
    exact ih _ (sq_nonneg _) ((pow_le_pow_left₀ hx h 2).trans (step_upper a))

def radix : ℕ := 2^48
def loStart (q : ℚ) : ℤ := max 0 ⌊(1+q/radix)*scale⌋
def hiStart (q : ℚ) : ℤ := ⌈(1-q/radix)⁻¹*scale⌉
def expLo (q : ℚ) := units (ticks false 48 (loStart q))
def expHi (q : ℚ) := units (ticks true 48 (hiStart q))

private theorem ticks_add (b : Bool) (n m : ℕ) (a : ℤ) :
    ticks b (n+m) a = ticks b m (ticks b n a) := by
  induction n generalizing a with
  | zero => simp [ticks]
  | succ n ih => rw [Nat.succ_add,ticks,ticks,ih]

theorem blocks {b : Bool} {a h : ℤ} (c d : ℤ) (x : ticks b 16 a = c)
    (y : ticks b 16 c = d) (z : ticks b 16 d = h) : ticks b 48 a = h := by
  rw [ticks_add b 16 32,x,ticks_add b 16 16,y,z]

theorem lo_value (q : ℚ) (a v : ℤ) (ha : loStart q = a) (hv : ticks false 48 a = v) :
    expLo q = (v:ℚ)/scale := by rw [expLo,ha,hv]; rfl

theorem hi_value (q : ℚ) (a v : ℤ) (ha : hiStart q = a) (hv : ticks true 48 a = v) :
    expHi q = (v:ℚ)/scale := by rw [expHi,ha,hv]; rfl

private theorem ticks_mono (n : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ticks true n a ≤ ticks true n b := by
  induction n generalizing a b with
  | zero => exact hab
  | succ n ih =>
    simp only [ticks,ite_true]
    apply ih
    · exact neg_nonneg.mpr (Int.ediv_nonpos_of_nonpos_of_neg (neg_nonpos.mpr (mul_self_nonneg _)) scale_pos)
    · exact neg_le_neg (Int.ediv_le_ediv scale_pos (neg_le_neg (mul_self_le_mul_self ha hab)))

theorem expHi_mono {a b : ℚ} (hab : a ≤ b) (hb : b < radix) : expHi a ≤ expHi b := by
  have rp : (0:ℚ) < radix := by norm_num [radix]
  have hp : 0 < 1-b/radix := sub_pos.mpr ((div_lt_one rp).mpr hb)
  have h : 1-b/radix ≤ 1-a/radix := sub_le_sub_left (div_le_div_of_nonneg_right hab rp.le) 1
  unfold expHi units
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Int.cast_le.mpr (ticks_mono 48 _ _)
  · exact Int.ceil_nonneg (mul_nonneg (inv_nonneg.mpr (hp.le.trans h)) (Nat.cast_nonneg _))
  · exact Int.ceil_mono (mul_le_mul_of_nonneg_right (inv_anti₀ hp h) (Nat.cast_nonneg _))

theorem exp_scaled (q : ℚ) : Real.exp (q:ℝ) = Real.exp ((q:ℝ)/radix)^(2^48:ℕ) := by
  rw [← Real.exp_nat_mul]
  congr 1
  change (q:ℝ) = (radix:ℝ)*((q:ℝ)/radix)
  field_simp [show (radix:ℝ) ≠ 0 by norm_num [radix]]

theorem expLo_le (q : ℚ) : (expLo q:ℝ) ≤ Real.exp (q:ℝ) := by
  rw [exp_scaled]
  apply ticks_lower _ _ (le_max_left ..)
  have h := Int.floor_le ((1+q/radix)*scale)
  have z : (units ⌊(1+q/radix)*scale⌋:ℚ) ≤ 1+q/radix :=
    (div_le_iff₀ (by norm_num [scale])).mpr h
  have h' := (Rat.cast_le (K := ℝ)).mpr z
  unfold loStart units at *
  push_cast at *
  rw [← max_div_div_right (Nat.cast_nonneg (α := ℝ) scale),zero_div]
  exact max_le (Real.exp_pos _).le (h'.trans (by linarith [Real.add_one_le_exp ((q:ℝ)/radix)]))

theorem le_expHi (q : ℚ) (hq : q < radix) : Real.exp (q:ℝ) ≤ (expHi q:ℝ) := by
  rw [exp_scaled]
  apply ticks_upper _ _ (Real.exp_pos _).le
  have ht : (0:ℝ) < radix := by norm_num [radix]
  have hq' : (q:ℝ) < radix := by exact_mod_cast hq
  have hv : 0 < 1-(q:ℝ)/radix := sub_pos.mpr ((div_lt_one ht).mpr hq')
  have h : 1-(q:ℝ)/radix ≤ Real.exp (-((q:ℝ)/radix)) := by linarith [Real.add_one_le_exp (-((q:ℝ)/radix))]
  have k := inv_anti₀ hv h
  rw [Real.exp_neg,inv_inv] at k
  have z : (1-q/radix)⁻¹ ≤ units (hiStart q) := (le_div_iff₀ (by norm_num [scale])).mpr (Int.le_ceil _)
  have z' := (Rat.cast_le (K := ℝ)).mpr z
  push_cast at z'
  exact k.trans z' 

end Band2500.Cert


namespace Band2500.Cert

open Real
open StageTwoBand.Row28 (H)

structure Row where
  t : ℕ
  x : ℕ
  b : ℚ
  d : ℚ
  l : ℚ
  g : ℚ
  root : ℚ
  u : ℚ
  e : ℚ
  a : ℚ
  c : ℚ
  cap : ℕ

namespace Row

def gap (r : Row) : ℚ := 1/(6.36*(r.l-2.4))
def m (r : Row) : ℚ := 1-r.gap-r.d
def θ (r : Row) : ℚ := (r.b/2+r.gap+r.d)/((1+r.b)/2)
def z (r : Row) : ℚ := max 106 (1.02*r.root*(r.l+0.693148))
def interp (r : Row) : ℚ := r.θ*r.a+(1-r.θ)*r.c
def j (r : Row) : ℚ := (1.651*expHi r.interp+8*r.l+60)/6.28

def Geometry (r : Row) : Prop :=
  515000 ≤ r.t ∧ r.t < r.x ∧ r.x^2 ≤ r.t^3 ∧ 0 < r.b ∧ r.b ≤ 1 ∧
  0 < r.d ∧ 0.964 ≤ r.m ∧ r.m < 1 ∧ 3 ≤ r.g ∧ 3 ≤ r.l ∧
  (r.t:ℚ) ≤ expLo r.l ∧ r.g+1/r.t < radix ∧
  expHi (r.g+1/r.t)*r.t ≤ r.x ∧ 0 ≤ r.root ∧ (r.t:ℚ) ≤ 3.14*r.root^4

def Edges (r : Row) : Prop :=
  0 ≤ r.u ∧ 0 ≤ r.e ∧ r.b*(1.5*r.l+9) < radix ∧
  (1+1/r.b)*expHi (r.b*(1.5*r.l+9)) ≤ (r.u^2+1)*r.g ∧
  (1+1/r.b)*0.02^2*(1+r.l) ≤ (r.e*r.g)^2 ∧
  4.5*r.z^2*(1.773*r.t*(1+1.5*r.l)+6.285*r.x)+2.508*r.t ≤ expLo r.a ∧
  7.539*(r.u+r.e)^2+1.254*(12*1.01^2/r.g^2) ≤ expLo r.c

def Mass (r : Row) : Prop :=
  r.interp < radix ∧ -2500*(r.gap+r.d) < radix ∧ -2500*r.gap < radix ∧
  0.22*r.t*r.l*expHi (-2500*(r.gap+r.d))+expHi (-2500*r.gap)/r.d*r.j ≤ (r.cap:ℚ)/1e18


end Row
end Band2500.Cert

namespace Band2500.Cert

def row1 : Row := ⟨517657, 372445847, 0.016, 0.020, 13.157068141, 6.578532135, 20.150141989, 3.779804916, 0.091153746, 34.388572339, 4.730228892, 2603200⟩
theorem row1_ok : row1.Geometry ∧ row1.Edges ∧ row1.Mass := by
  have h0 := lo_value (row1.l) 100000000000004674329595744097787246573716402053833007812500000000 51765700064522014114052033963108526799581189460231473020249786367371343 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000306336864855889405878066414333624700899380652673473456026 100020078108126812504069312613467394122095201459420297110266687869 rfl rfl rfl)
  have h1 := hi_value (row1.g+1/row1.t) 100000000000002337164796550878730752214581808549970404188246120063 71948384053793169384940398679271821037363674518387823492367387695254 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000153168432224059441629340657491655116700393415730890336323 100010038550195280731556319101059731419927056008521987255274855576 rfl rfl rfl)
  have h2 := hi_value (row1.b*(1.5*row1.l+9)) 100000000000000163342987272585827085953627780193422420647211025309 158370911242769147859318452355036841807565945771624725068399917227 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000010704846014469144662024015316853229288641594298227232990 100000701555249254028921703579199354846123059978958869113053307382 rfl rfl rfl)
  have h3 := lo_value (row1.a) 100000000000012217275134318583695858251303434371948242187500000000 86053236179149779858157343202292859464383813425819902823875477881405821799251079 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000800671346408026798665849443352008729307738920666287572318 100052486566528619577203768856202041520681655479614835902307334581 rfl rfl rfl)
  have h4 := lo_value (row1.c) 100000000000001680514888846573740011081099510192871093750000000000 11332149776460385301571315465895913953235384063779105809545839927001 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000110134223816095867447692463161465577878825812036690094052 100007218016974347703232274914123212081974698779189794453712931810 rfl rfl rfl)
  have h5 := hi_value (row1.interp) 100000000000002564455478596964140667883633462761919273291423135637 136416863183020637060432187268136994210236032423635637633669838553147 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 100000000168064154386556286747710466330811735240564604845165179540 100011014859003673177875348589068257090730406267322126132844855910 rfl rfl rfl)
  have h6 := hi_value (-2500*(row1.gap+row1.d)) 99999999999969254205120973163718925404047101857755357873526379360 2602609403609141288941552384 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 99999997985043607108034099275734785605238822547400052781655327699 99868034967035250359021405477508528344955323276424971187351692923 rfl rfl rfl)
  have h7 := hi_value (-2500*row1.gap) 99999999999987017773514967900708721162809598470882896726313566578 13493763363497504414581354303385999976182121376595 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row1]) (blocks 99999999149196808696211486440370381386847018463559704705389379530 99944257303834358746237892508122190986129932517671251883838739559 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row1]

def row2 : Row := ⟨7532922, 20674985126, 0.016, 0.014, 15.834793574, 7.917396652, 39.355773787, 3.541882648, 0.082592071, 40.091969871, 4.597977836, 4283300000⟩
theorem row2_ok : row2.Geometry ∧ row2.Edges ∧ row2.Mass := by
  have h0 := lo_value (row2.l) 100000000000005625648773133207214414142072200775146484375000000000 753292201269894263902488809442522844539449100286270895836228237495766324 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000368682518675681493826830025526223621293157067390450649076 100024164896740283082239133756298155302536915380121081454293393319 rfl rfl rfl)
  have h1 := hi_value (row2.g+1/row2.t) 100000000000002812824385767539308978151146990462240979687532625978 274461690929991820945466625532535427504438745522396697954418049638759 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000184341259115567362408005878260815214727700224282974649035 100012081718527096086828252212747664990161627081704907637900396022 rfl rfl rfl)
  have h2 := hi_value (row2.b*(1.5*row2.l+9)) 100000000000000186174647529924533138654185914148986356321097997148 168882841974386250470576004870263786971862625581989606641917942146 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000012201141701265462140069812959697504146518630228720479677 100000799617219406798087911649641095495333412617578584061686851187 rfl rfl rfl)
  have h3 := lo_value (row2.a) 100000000000014243528977075925467943307012319564819335937500000000 25806035097803440192496265255144569833313972865918541210383482422703917998158530674 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000933463919398355789345606724031651687677957862099715120561 100061194207156088294792771027461972851233866165837906157260890337 rfl rfl rfl)
  have h4 := lo_value (row2.c) 100000000000001633529875277872633887454867362976074218750000000000 9928334530624637167051821331613867189558809537011377204716049544832 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000107055013963513666579373417925889912237917745418640832809 100007016203515403903706372235996166449552156742948196434047417884 rfl rfl rfl)
  have h5 := hi_value (row2.interp) 100000000000002470143632404984183054750513666751828769904460224484 104611252365137946573385032685852840721367110466706645138881072084275 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 100000000161883333224322111782926881704367070590945987716696118628 100010609748911654758330551347020721527598333126341718577777089117 rfl rfl rfl)
  have h6 := hi_value (-2500*(row2.gap+row2.d)) 99999999999977170798688516465279074117845719113509166963720748551 12384907845435589361859857943624864093 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 99999998503865474042537001189034698537108782264723983542755725715 99901997380938742891484527049779708536900649012236558841428916402 rfl rfl rfl)
  have h7 := hi_value (-2500*row2.gap) 99999999999989605296564314087306088747640611942653693822111051855 19642630448408786356745609486050250654537166974564707 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row2]) (blocks 99999999318772717959205679435224393683502552411945860475325660000 99955365053049721586595452983842991186591417603880334070418432610 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row2]

def row3 : Row := ⟨44899723, 300860721441, 0.016, 0.014, 17.619942185, 8.809971068, 61.493399625, 3.421329023, 0.078060539, 43.866007823, 4.527406612, 143170000000⟩
theorem row3_ok : row3.Geometry ∧ row3.Edges ∧ row3.Mass := by
  have h0 := lo_value (row3.l) 100000000000006259860962032348652428481727838516235351562500000000 4489972307053877578437475078669762657528766989075177160878025919404819176 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000000410246248849249082036080788628153702134384344730920887813 100026889512690951258207674287715687423103513888540276555989244064 rfl rfl rfl)
  have h1 := hi_value (row3.g+1/row3.t) 100000000000003129930480224675217818918585822928645432010488397443 670072554806488785121867317684534028086235783186820212081935109720552 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000000205123124162378585012375700495135683966173452072767962692 100013443852656204254002659844064110369384784197658444609373367464 rfl rfl rfl)
  have h2 := hi_value (row3.b*(1.5*row3.l+9)) 100000000000000201395740063503986643445665997580224075037453843485 176275620986715961880383352281708320857608943509308476065475986211 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000000013198671221672808587896490823568238002318061682576672733 100000864991858159466053911533438793044362285526092242566063568803 rfl rfl rfl)
  have h3 := lo_value (row3.a) 100000000000015584336602714188302343245595693588256835937500000000 1123996970417436076251036296968940792093491633025906069375718564164073876523559983538 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000001021335088811024243104162017850885757091045846075925763482 100066956621983693814545768405647821360106466425885202472785093844 rfl rfl rfl)
  have h4 := lo_value (row3.c) 100000000000001608457939994423213647678494453430175781250000000000 9251831380475561867244496733079281921957373687032409800351993580189 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000000105411899611032014835568262473231654332632474744782708045 100006908512876028003411538572231370038581424807696393878435287189 rfl rfl rfl)
  have h5 := hi_value (row3.interp) 100000000000002497926412545807746023691159423961093008676264332224 113120395108515699290124008636843149755505597847297915073242374099148 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 100000000163704105506595182491700533916327668174474617515096493871 100010729087775155763094801142595038852139299824359819385948648471 rfl rfl rfl)
  have h6 := hi_value (-2500*(row3.gap+row3.d)) 99999999999978389994541852442819713380946890604950715231710528968 383066983804397173150352655714612877115 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 99999998583766692323272672134358488804737052665028076283883284590 99907228792408690031788074802798793324132112795433008994839643811 rfl rfl rfl)
  have h7 := hi_value (-2500*row3.gap) 99999999999990824492417650368048492980581338255431669188864213309 607549389447631866084435069232753935883918095811363013 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row3]) (blocks 99999999398673936891072111184950947177688953508390285346658959284 99960599259140991523831360364123281087434630768881214940261921589 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row3]

def row4 : Row := ⟨171278855, 2241587140796, 0.012, 0.014, 18.958803519, 9.479401751, 85.939639138, 3.597515775, 0.086559742, 46.684331769, 4.629796900, 1214800000000⟩
theorem row4_ok : row4.Geometry ∧ row4.Edges ∧ row4.Mass := by
  have h0 := lo_value (row4.l) 100000000000006735520059564237271843012422323226928710937500000000 17127885529739206274236305766709984613256153972605637979910826962103370265 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000000441419043597840845300556884388448091049187019211212132207 100028933023169356226930027970726561457473317552110316109478056596 rfl rfl rfl)
  have h1 := hi_value (row4.g+1/row4.t) 100000000000003367760028836653257884296075602447496408943422403260 1308735475127863902630731350841627721510498855947960233003813666197349 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000000220709521493398655456033494650805385616889641212229824324 100014465465332180056809694161440353167299951307911922595772810638 rfl rfl rfl)
  have h2 := hi_value (row4.b*(1.5*row4.l+9)) 100000000000000159608668803201935679486505352698460619471725788430 156714965559597726577682729726827468859217354935181596126357162433 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000000010460113719233703604125053061841780363863632857112888231 100000685516362320524109673644850264907307032515597206448860378124 rfl rfl rfl)
  have h3 := lo_value (row4.a) 100000000000016585606406138708734943065792322158813476562500000000 18825550233109868371308344161176225240738839826173866509435496845491277720838141551624 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000001086954307339964565089829977979236158941827742070224974425 100071260014991893161202523047522038094523512015095285569610944748 rfl rfl rfl)
  have h4 := lo_value (row4.c) 100000000000001644834277669815492117777466773986816406250000000000 10249324561825817513784315674454313641828588373033477279542601984269 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000000107795859279467877907050938174160223953411854977949829799 100007064758972275290026265342428266196503412866264608987972992405 rfl rfl rfl)
  have h5 := hi_value (row4.interp) 100000000000002515751803581648403836550660343924877179040964079529 118940897519484630055333918574574889713587462105593693814511515580554 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 100000000164872310335439229332110231394741106997316637532252758620 100010805655490135925040515568992956902934741455513972302954583542 rfl rfl rfl)
  have h6 := hi_value (-2500*(row4.gap+row4.d)) 99999999999979131879805949684624271909248518061220743014167103362 3091560444571730094046594178006679509482 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 99999998632386884314404090201791626219396086732061600621692341329 99910412260037017975312015862718575514922881099150629097021560794 rfl rfl rfl)
  have h7 := hi_value (-2500*row4.gap) 99999999999991566377681747794352466318993710844749350744316845848 4903256453705711406606286473450100658792807761390014213 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row4]) (blocks 99999999447294129278419047398928626467985433388399889148592651186 99963784427378527071709828213535037246897466306943009719021984343 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row4]

def row5 : Row := ⟨653376984, 16701125817501, 0.012, 0.014, 20.297664833, 10.148832413, 120.104297113, 3.512851579, 0.083517896, 49.493583465, 4.581466532, 7575300000000⟩
theorem row5_ok : row5.Geometry ∧ row5.Edges ∧ row5.Mass := by
  have h0 := lo_value (row5.l) 100000000000007211179149990698533656541258096694946289062500000000 65337698495751187663236259781679168590331455555818633914173563864241066849 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000000472591837890488602064928723749228174429011604653244301505 100030976575365359040675890905386098093172730995178694070017257552 rfl rfl rfl)
  have h1 := hi_value (row5.g+1/row5.t) 100000000000003605589574295775859032626164196450884076386601810842 2556123984443223855967841322344766402079487827626193746002568916939632 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000000236295918620222512110146111614122358396528298886624592399 100015487088430134010005930453320843069082313266723710843575693096 rfl rfl rfl)
  have h2 := hi_value (row5.b*(1.5*row5.l+9)) 100000000000000168170532430878266456138233945271450326044844442399 160537595173548092259626295771985920287698281762083896389701226993 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000000011021224013997365697032860496422190949542178987230917575 100000722289545439905586758495535750723881304480354678444250611468 rfl rfl rfl)
  have h3 := lo_value (row5.a) 100000000000017583653098895979383087251335382461547851562500000000 312456949506975671307895436894091429941718575213161632335790239365582908383016748041936 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000001152362296128839847844064136059669237337739876673836507079 100075549739453757437416130246392699933235977656327570964133037143 rfl rfl rfl)
  have h4 := lo_value (row5.c) 100000000000001627663881720309291267767548561096191406250000000000 9765750710078515969262265815931830328756651508751932672126162964900 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000000106670580209314384963771727650342682864166535815141396884 100006991007500409708127391176288581764713349657466691815798420533 rfl rfl rfl)
  have h5 := hi_value (row5.interp) 100000000000002535360881695864013791157435739653474438400284583196 125690351976941035254910327396744357507248445499250650290769626314078 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 100000000166157410880859463463063355748423054616835363287989055237 100010889884975371154341850638144251708076917358841671427936919973 rfl rfl rfl)
  have h6 := hi_value (-2500*(row5.gap+row5.d)) 99999999999979762769408819653908189158301952120162828658892977696 18255608071858574517631483892247522364131 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 99999998673732864771193286359897655663330301169498110909827698502 99913119519412809961877234104855369785788909422001885094413687623 rfl rfl rfl)
  have h7 := hi_value (-2500*row5.gap) 99999999999992197267284617920532292103085057492688920929494188915 28953639981987275031449534396919649278198978050200766734 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row5]) (blocks 99999999488640110072144779573838074874177662799750457012247358490 99966493132972958405099684947450038886634120730739412603975880704 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row5]

def row6 : Row := ⟨1993948318, 89037067177104, 0.012, 0.014, 21.413382591, 10.706691293, 158.743540530, 3.449865547, 0.081213467, 51.828457622, 4.544720088, 28864000000000⟩
theorem row6_ok : row6.Geometry ∧ row6.Edges ∧ row6.Mass := by
  have h0 := lo_value (row6.l) 100000000000007607561724043421236274298280477523803710937500000000 199394832120087190152046871228289012878872655922971799786055103827592881172 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000000498569166389746753903821457154705451753928425164631180949 100032679567414641096589154872044895228336473679034346287458015434 rfl rfl rfl)
  have h1 := hi_value (row6.g+1/row6.t) 100000000000003803780861311851698518569401459756827800597552763675 4465364837539667906152687876338859295090805715299764556254206420912105 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000000249284582837642787480805970583988614717640139964460913352 100016338448979695731321715014062344745929064326996169662063105596 rfl rfl rfl)
  have h2 := hi_value (row6.b*(1.5*row6.l+9)) 100000000000000175305418763827299609876559105802022766201371338336 163794250918620205141990264633893307085268226324546547960392632222 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000000011488815924766140293689689046968499116509971747013595447 100000752933874935094367001124017986406658570672155198231568302565 rfl rfl rfl)
  have h3 := lo_value (row6.a) 100000000000018413167034481148220947943627834320068359375000000000 3227105405404420084108534619827292742666668708885920903505737284943992587370758088792679 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000001206725322052575387474691655279627936014087326217428725886 100079115229829964841498350728915076239069366681188020503856666792 rfl rfl rfl)
  have h4 := lo_value (row6.c) 100000000000001614608922295701631810516119003295898437500000000000 9413407426432716277745984843375213871836398688512561570197736484919 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000000105815010387554329970133125809071497934615169331513316168 100006934932972449568497667986618449529147724632330496273705034924 rfl rfl rfl)
  have h5 := hi_value (row6.interp) 100000000000002553123144764967221684297974858796577977537735078935 132134148643400915855980656579228335588294364499601221727848613105224 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 100000000167321478555297141652113101134941500952077739859713732858 100010966181651170993960597775891595279008288753674300389356151992 rfl rfl rfl)
  have h6 := hi_value (-2500*(row6.gap+row6.d)) 99999999999980220638881009066782140319476400803970810513383230825 66238397313867276010097684420345230155438 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 99999998703739798107134632300115047002562513995636192387693309099 99915084364606770397438171704237356170596390515655811403473121717 rfl rfl rfl)
  have h7 := hi_value (-2500*row6.gap) 99999999999992655136756807447273782850932447853554300614564217513 105054989198976646352791773438553357687151915369084912978 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row6]) (blocks 99999999518647043652618533815890693948099701835595563526674968383 99968459027787715557022077377380111362408759098215417544960331097 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row6]

def row7 : Row := ⟨6085047360, 474674546393709, 0.012, 0.010, 22.529100348, 11.264550172, 209.813572541, 3.392845666, 0.079089429, 54.158285206, 4.510844049, 94499000000000⟩
theorem row7_ok : row7.Geometry ∧ row7.Edges ∧ row7.Mass := by
  have h0 := lo_value (row7.l) 100000000000008003944297740872571012005209922790527343750000000000 608504736955567875893191493730392368142325805539746112802655338269646807056 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000000524546494872469954213287357751690243327234703343671467852 100034382588455234953009006659170670675392308686973058268261008084 rfl rfl rfl)
  have h1 := hi_value (row7.g+1/row7.t) 100000000000004001972148218438030120093752545584939014969822528494 7800671347533953643769218530595646989739576308009863083646682587265584 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000000262273247049574586679075127372552274121155206807982371084 100017189816775812616511343632238866799310358483759679906293943286 rfl rfl rfl)
  have h2 := hi_value (row7.b*(1.5*row7.l+9)) 100000000000000182440305090381449159906018941854839891704030011181 167116970978082550928966846735368156869200320777151459735617975018 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000000011956407835118006187031517076343099622659872907277033825 100000783578213793498588087944138675536524905755261614022005582911 rfl rfl rfl)
  have h3 := lo_value (row7.a) 100000000000019240888067173500530770979821681976318359375000000000 33162282476664547640811587517868998236195820787535273925644784148129556521050945695237388 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000001260970848320398554526507129469781218637458771598040979483 100082673140411618869493081981598969164830003570661584901818186080 rfl rfl rfl)
  have h4 := lo_value (row7.c) 100000000000001602573735581813707540277391672134399414062500000000 9099859337683483574927409047776035381578184603007272945301979793872 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000000105026272390241490997961205787170102908777698615338815881 100006883238667755040815138494240275981927278430663973013956887043 rfl rfl rfl)
  have h5 := hi_value (row7.interp) 100000000000002432592849916649837951011602722940242615538876487587 94118541237394688731656187973215825636841604876115891483392278873724 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 100000000159422405139213140897741791850785051763935412204127699170 100010448452547659528279611009241475847484355939336926575122696098 rfl rfl rfl)
  have h6 := hi_value (-2500*(row7.gap+row7.d)) 99999999999984180464363191927563433059886382776855786248190507610 4589025124959638006201003670816033643528091110 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 99999998963250917880307493876539049131326306738567100851675220260 99932078688774636887474014671688162873677738494281431476616013163 rfl rfl rfl)
  have h7 := hi_value (-2500*row7.gap) 99999999999993062248560191158633694876159261501352152697669713335 330432292178513391716307966780150538860694100648022457007 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row7]) (blocks 99999999545327522674307311515136687902764437689420733514558382395 99970207023447195644990186349778700439644337919967858834355047935 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row7]

def row8 : Row := ⟨23212613528, 3536600965810922, 0.012, 0.010, 23.867961656, 11.933980826, 293.223381760, 3.331312519, 0.076747527, 56.948057110, 4.473606147, 334120000000000⟩
theorem row8_ok : row8.Geometry ∧ row8.Edges ∧ row8.Mass := by
  have h0 := lo_value (row8.l) 100000000000008479603386035705625545233488082885742187500000000000 2321261356450353451171873464553671424631683584580587728661450745711173991571 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000000555719289051332077877915023916661343561028415351978104366 100036426251974578346860809406960849956444885997108065119360403657 rfl rfl rfl)
  have h1 := hi_value (row8.g+1/row8.t) 100000000000004239801692322794936048768769137091259711170587484306 15235686224679318850682350897217731193599137925969958488201090394680490 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000000277859644094090706945346899115438813424204962549858209997 100018211467696524913484384972187615173813217674135890525529385254 rfl rfl rfl)
  have h2 := hi_value (row8.b*(1.5*row8.l+9)) 100000000000000191002168679688476115139316675708554445212173170464 171193328823524418050959677946638049290542245447782248987231655154 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000000012517518127375493316596719039127423724446808991688098055 100000820351432808300813521090636930930967152664896239389367532103 rfl rfl rfl)
  have h3 := lo_value (row8.a) 100000000000020232014147580912322155199944972991943359375000000000 539792639089798315273320196721777774406073414476300471080735764288383565821863620688668139 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000001325925287966117807887228032390821270318423340874333039862 100086933604468375145245457486023216822183585223975450708634744296 rfl rfl rfl)
  have h4 := lo_value (row8.c) 100000000000001589344175201290454424452036619186401367187500000000 8767231288780002977668123724148655817972463229227917163975424680507 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000000104159259920236700594585233758030109505410052113399890559 100006826414243631572423935702219016566663668225473875427134556860 rfl rfl rfl)
  have h5 := hi_value (row8.interp) 100000000000002448677790966883995288867155344942755312994034729263 98477702190280446287068874648231631332888832509753788584831728667101 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 100000000160476547837567356630017758396112308837658294746456180050 100010517544085533929924917965271786498901482037813728808138891176 rfl rfl rfl)
  have h6 := hi_value (-2500*(row8.gap+row8.d)) 99999999999984613141070748978474133856475981303152114209138799439 15510919693931262419806526277179198653275792858 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 99999998991606818296811551969399020229753850136225875590697032016 99933935776135038440063769863285056823558788200151002855914529254 rfl rfl rfl)
  have h7 := hi_value (-2500*row8.gap) 99999999999993494925267748286403218544562049361013432894866117834 1116862211188740353890309119286642085561728048647134810882 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row8]) (blocks 99999999573683423255866952232234387713464474740922074620869623681 99972064819365343009910824341410388488008106103961141008156591360 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row8]

def row9 : Row := ⟨110686366697, 36824867918270106, 0.009, 0.010, 25.429966515, 12.714983255, 433.302426354, 3.532335767, 0.085622290, 60.195344386, 4.592870838, 1217000000000000⟩
theorem row9_ok : row9.Geometry ∧ row9.Edges ∧ row9.Mass := by
  have h0 := lo_value (row9.l) 100000000000009034538988927920399873983114957809448242187500000000 11068636684355821138321629468545631834517025386228080176364167229818281242749 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000000592087548931191766213832538994587570140932821026716239863 100038810578848971812361720437330428106667511448517586571370552557 rfl rfl rfl)
  have h1 := hi_value (row9.g+1/row9.t) 100000000000004517269493579195549550041176893794978880339175224621 33269560606103156550621704192002190501478929071174132735774649184991191 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000000296043773969409052653168149340614457316174475666255776312 100019403406959676620371227824586780968555482795579855050785447662 rfl rfl rfl)
  have h2 := hi_value (row9.b*(1.5*row9.l+9)) 100000000000000150743257148811210161375063214722126356266944671288 152852703268437305504224065843084735583955494314588034998466193576 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000000009879110100992468104995222811001138365270791553949827261 100000647439455426857716730790139505814831514134721918500090189198 rfl rfl rfl)
  have h3 := lo_value (row9.a) 100000000000021385682340024914083187468349933624267578125000000000 13883721811062791691644966929122894681574424106774702651065523265963070561185132164551058836 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000001401532087657183777652979919732731411348090866849688803345 100091893002024151680254876919254175789382230283057780059584878335 rfl rfl rfl)
  have h4 := lo_value (row9.c) 100000000000001631715505112651953822933137416839599609375000000000 9877759798483079975732022707709846889280944332655286342385615797312 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000000106936107400238541288032806671070188191666483441602214504 100007008410308436170461057230724960232503450855800172527426992528 rfl rfl rfl)
  have h5 := hi_value (row9.interp) 100000000000002466797686380139955703000776719383999314249610139583 103630648419834345315832333758357479565216598188392557457063330042640 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 100000000161664053305283188689019602164254520572845891024396852225 100010595376659238333011061168052907538042113461532528560864734465 rfl rfl rfl)
  have h6 := hi_value (-2500*(row9.gap+row9.d)) 99999999999985054347024449119125566515458679010418255807008045660 53700839132188256045826076249849161543460177731 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 99999999020521691391113092797900773175843842315491961200188667051 99935829507325684089817522948678226823560722086169477896703807309 rfl rfl rfl)
  have h7 := hi_value (-2500*row9.gap) 99999999999993936131221448505428572547478811124751046395830861498 3866723516036212739980387224639643024112672927348481668955 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row9]) (blocks 99999999602598296518477774550103732928289121737473499860070751136 99973959273094912907283979298869217274478331941968399520518746347 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row9]

def row10 : Row := ⟨659742156855, 535872356254252856, 0.009, 0.010, 27.215114926, 13.607557461, 677.035041181, 3.449715912, 0.082663742, 63.897827083, 4.544913972, 4385800000000000⟩
theorem row10_ok : row10.Geometry ∧ row10.Edges ∧ row10.Mass := by
  have h0 := lo_value (row10.l) 100000000000009668751106772788261878304183483123779296875000000000 65974215803962316228192686363714021231346371172972939621895545562231351715250 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000000633651274541000498604754826111148234668216873423340553154 100041535593436524207596706210550432084470363429493266809587783958 rfl rfl rfl)
  have h1 := hi_value (row10.g+1/row10.t) 100000000000004834375552676623607376922663004064305365766154551024 81224513258249602796629307698862053667183857293969811824015995216403054 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000000316825636722099965824240706057500979842077296886118174448 100020765640656053616790312738928365352624700901720593170091803616 rfl rfl rfl)
  have h2 := hi_value (row10.b*(1.5*row10.l+9)) 100000000000000159305120739716952844352578271496196939913915905558 156581123623571450034290959065466004757188240440539009150708851417 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000000010440220393343072914974590215518530800896167849571285076 100000684212624386314930952636396982847638017393502487512965006135 rfl rfl rfl)
  have h3 := lo_value (row10.a) 100000000000022701068432340321123774629086256027221679687500000000 562955034986779680467083945244523404669876138908135315929750091414211653964909228549318578967 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000001487737231848496664423169366623833442544796124590917885801 100097547893540574922388743185171879303939170567294132565738961483 rfl rfl rfl)
  have h4 := lo_value (row10.c) 100000000000001614677803729591687442734837532043457031250000000000 9415232712459342860859248884743756858160884372379608031333905137064 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000000105819524601210525400692550193802007821938245229633678249 100006935228836472414349832071926682492425893352880782427588072099 rfl rfl rfl)
  have h5 := hi_value (row10.interp) 100000000000002485558972923173622472791578783521249340557553828796 109250285491958593467774044561759711258955295175027551724548367081737 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 100000000162893592982162695143336888540931740138064056086387669692 100010675964341500399762355918123094966705096917721516169138890402 rfl rfl rfl)
  have h6 := hi_value (-2500*(row10.gap+row10.d)) 99999999999985490569292483001989837234119977800777556461992753256 183329513712462449128979130386381055039547298003 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 99999999049109953673056463717309704791682194007973447584116823575 99937701882967742935023905610668616918313842659056805194771107266 rfl rfl rfl)
  have h7 := hi_value (-2500*row10.gap) 99999999999994372353489482465781484198206728819448795405861251999 13200623180404533888095336504827991517888122339253714729238 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row10]) (blocks 99999999631186558966829272802838853380591219080269695230050458675 99975832363127846699954970448328639460524675784594486416049497608 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row10]

def row11 : Row := ⟨7680409551328, 21285142819003271708, 0.009, 0.010, 29.669693990, 14.834846993, 1250.586346090, 3.351411961, 0.079054387, 68.975568820, 4.486267871, 20099000000000000⟩
theorem row11_ok : row11.Geometry ∧ row11.Edges ∧ row11.Mass := by
  have h0 := lo_value (row11.l) 100000000000010540792768409801283269189298152923583984375000000000 768040956159138999722434031652035297371992950883291071186633125350481999753122 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000000690801397256501170197765214680487726443225186816585766785 100045282609693896610854259597319235131522829270679920412629617760 rfl rfl rfl)
  have h1 := hi_value (row11.g+1/row11.t) 100000000000005270396383494681933480841136672415886595319964645787 277135517949067053854466424862746465521546146879966014674179102213729406 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000000345400697985206582669445642775120783969376767487590557757 100022638742280636909309290246143483614898000863080634494386255445 rfl rfl rfl)
  have h2 := hi_value (row11.b*(1.5*row11.l+9)) 100000000000000171077683171816667527651382726315751462487394181052 161856648041255185581964580767471528842058137057220535747038481284 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000000011211747044976683891649356314783910674053708832036997280 100000734775753762219762631699649880031998119667738742430981480983 rfl rfl rfl)
  have h3 := lo_value (row11.a) 100000000000024505044684985932690324261784553527832031250000000000 90304402750229077059879769386876084846119374891466856121588321978895143173802511799793211275523 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000001605962621370620881998198113166162199402200936805416877160 100105303771037331274978816701376190413431994847819675001274264672 rfl rfl rfl)
  have h4 := lo_value (row11.c) 100000000000001593842523206490113807376474142074584960937500000000 8878945305135377729083098395948927236135372940957342129701583882874 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000000104454063655412960714495365612480350130247757731899046613 100006845735821947235332533417454405804122930120451915840550780327 rfl rfl rfl)
  have h5 := hi_value (row11.interp) 100000000000002514188940067579440600279219336531040834398417037583 118418817395023752557605261866660460512692097033400875151201193396969 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 100000000164769886512012392262845309116354319682582352313956348433 100010798942317356225115603418022314517314352741491403682105903165 rfl rfl rfl)
  have h6 := hi_value (-2500*(row11.gap+row11.d)) 99999999999985997120752479998975718387370450283003940877159728408 762880010758952794868598558200505607485703310900 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 99999999082307309845264354751396286941315312765729745525718465205 99939876173202742139365635294183403364800896187980242903752266604 rfl rfl rfl)
  have h7 := hi_value (-2500*row11.gap) 99999999999994878904949479552748980398841158600420424610009218449 54931098381070934787231545168178182083392418644043602176932 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row11]) (blocks 99999999664383915332274158046391170839744913915251556714384347704 99978007482946968064117181162340815897288804354382504287090857385 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row11]

def row12 : Row := ⟨272862960717968, 4507304313678202622704, 0.009, 0.014, 33.239990811, 16.619995403, 3053.189321507, 3.233769083, 0.074557313, 76.338503749, 4.413647691, 141560000000000000⟩
theorem row12_ok : row12.Geometry ∧ row12.Edges ∧ row12.Mass := by
  have h0 := lo_value (row12.l) 100000000000011809217003744265639397781342267990112304687500000000 27286296107498556538820497391038263213697716056100818619553965815203676968249192 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000000773928848552167793129682551747696218690992829090425610762 100050733065691240243102113569349397546274148317543949126727731341 rfl rfl rfl)
  have h1 := hi_value (row12.g+1/row12.t) 100000000000005904608500984304346028165222632160108495253382432605 1651856409351236806433918920179672453332066540763315296453020563728510679 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000000386964423469203268476979015950493613399194410104619042972 100025363316352723700121709331993394841928405373506263165678007178 rfl rfl rfl)
  have h2 := hi_value (row12.b*(1.5*row12.l+9)) 100000000000000188201410348831997857359153851343538210215765437468 169849043293694728334309667004584772250721082653405510813484785019 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000000012333967629381675992580005975048826029308742322483748616 100000808322169415351724989750181288784434816372508802255221841895 rfl rfl rfl)
  have h3 := lo_value (row12.a) 100000000000027120884648823562201869208365678787231445312500000000 142360968838866419040853023040786486679181017076320101115524766406237861198917257248141498109331252 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000001777394312140712466916696639539258092584379440946939327393 100116551180764982737486403851405865026556521257692532201887395659 rfl rfl rfl)
  have h4 := lo_value (row12.c) 100000000000001568042652522194657649379223585128784179687500000000 8257010507622362893775561178462481241004016355415255174461882260170 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000000102763243328495164258750772153373585120436570235687971386 100006734918696782639140365605958925793151905457591385857445415212 rfl rfl rfl)
  have h5 := hi_value (row12.interp) 100000000000002763294601706851475230377219247313138565834207880293 238745407507946090657635531298172511430495947212292887746323221482277 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 100000000181095275181435209449947137908770999550851782867173131797 100011868964249377220006766079961909759581801689497126109222117425 rfl rfl rfl)
  have h6 := hi_value (-2500*(row12.gap+row12.d)) 99999999999983037268125130256519285772181898903187892539587919185 183756506056874072741347179140957826364112083 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 99999998888330410027488638623425342105814304775300749910094338554 99927172153705336832943743612114000891955608219249300185906703260 rfl rfl rfl)
  have h7 := hi_value (-2500*row12.gap) 99999999999995471766000929337478335362560545912139426839433129091 291440290555220608595509182337644496753834405449931815719922 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row12]) (blocks 99999999703237657077237783689732035454877593336323824131242622404 99980553274186258182070608534739161145444129249183739790291537146 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row12]

def row13 : Row := ⟨100000000000000000000, 1000000000000000000000000000000, 0.006, 0.020, 46.051701861, 23.025850928, 75122.077179955, 3.260792038, 0.077148119, 102.602548989, 4.431141966, 24820000000000000000⟩
theorem row13_ok : row13.Geometry ∧ row13.Edges ∧ row13.Mass := by
  have h0 := lo_value (row13.l) 100000000000016360851113361718489613849669694900512695312500000000 10000000011153190950738159398017894791311025574625610103153976692258816649333247900614 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000001072224744313515340889704080227994039095737522527675544222 100070294015137522634041364822136563664845128221787051435607109415 rfl rfl rfl)
  have h1 := hi_value (row13.g+1/row13.t) 100000000000008180425555793350018733091030840061662721582305280622 999999998060484968007821205690410438743628491828879306036151759089072994973 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000000536112370661533423436458080877346802855965624164380862235 100035140833174167379215812935265445085630108607554193684768781848 rfl rfl rfl)
  have h2 := hi_value (row13.b*(1.5*row13.l+9)) 100000000000000166432313885778448422196055994219842026761048397313 159754059215912812976183238923621752377494090907737783828613035894 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000000010907308123413214171606519935780975831912785785576388350 100000714823899990889381448517856046600681468942155829420706561024 rfl rfl rfl)
  have h3 := lo_value (row13.a) 100000000000036451747927301880736195016652345657348632812500000000 36284475957934271857421427690139989894597311917258691057324220872953539913837032497001678287662025453219768759 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000002388901780697478792365804321462341527601296592392298325276 100156681682915648519576303684853186818453768058632851960611425719 rfl rfl rfl)
  have h4 := lo_value (row13.c) 100000000000001574257867531514420988969504833221435546875000000000 8402731848245465142660341281461230413169689156667809436702411762437 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000000103170563659765343001338811080225974919143687539164639433 100006761614643377378853453142872746491011683079969188080796202376 rfl rfl rfl)
  have h5 := hi_value (row13.interp) 100000000000003418811368006223728768173895562440997489360356602319 1510979520966231017240316956644195600093033372103194964525722044862241 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 100000000224055222064655760573140467419807973171312324984906231232 100014684761122282072754226690635197907810468316676591794045131277 rfl rfl rfl)
  have h6 := hi_value (-2500*(row13.gap+row13.d)) 99999999999979037227704030491667926616118907542594527816141037410 2368493217737276544205646616250408074460 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 99999998626183764248053641471887924269443134547944276187962824605 99910006097379322519616843295358107392307787734528395123601837999 rfl rfl rfl)
  have h7 := hi_value (-2500*row13.gap) 99999999999996800796098028704285537459106771989315639542929966422 12279939880349265596143683416025208508442159561481739806862133 (by norm_num [loStart,hiStart,Row.interp,Row.θ,Row.gap,radix,scale,row13]) (blocks 99999999790336973300198734414938041996213900838732692234858164920 99986260467827983803567078417947238971770988390863993798056844549 rfl rfl rfl)
  simp only [Row.Geometry,Row.Edges,Row.Mass,Row.j,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Row.m,Row.θ,Row.z,Row.interp,Row.gap,radix,scale,row13]

end Band2500.Cert

namespace Band2500.Cert.Row

open Real Complex
open StageTwoBand.Row28 (H)

private theorem lift_le {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h

theorem geometry_bounds {r : Row} (ok : r.Geometry) :
    (r.t:ℝ) ≤ r.x ∧ r.t < ⌊(r.x:ℝ)⌋₊ ∧ 3 ≤ Real.log ((r.x:ℝ)/r.t) ∧
    Real.log (r.x:ℝ) ≤ 1.5*Real.log r.t ∧ Real.log (r.t:ℝ) ≤ r.l ∧ (r.g:ℝ) ≤ H r.x-H r.t := by
  obtain ⟨ht,hx,hpow,_,_,_,_,_,hg,_,hl,hcut,hxg,_,_⟩ := ok
  have htr : 0 < (r.t:ℝ) := by exact_mod_cast (by omega : 0 < r.t)
  have hxr : (r.t:ℝ) ≤ r.x := by exact_mod_cast hx.le
  have hxp := htr.trans_le hxr
  have hl' : Real.log (r.t:ℝ) ≤ (r.l:ℝ) := (Real.log_le_iff_le_exp htr).mpr
    ((show (r.t:ℝ) ≤ (expLo r.l:ℝ) by exact_mod_cast hl).trans (expLo_le _))
  have pow3 : (r.x:ℝ)^2 ≤ (r.t:ℝ)^3 := by exact_mod_cast hpow
  have sizes := Real.log_le_log (by positivity) pow3
  rw [Real.log_pow,Real.log_pow] at sizes
  norm_num only [Nat.cast_ofNat] at sizes
  have g' : (r.g:ℝ)+1/r.t ≤ Real.log ((r.x:ℝ)/r.t) := by
    apply (Real.le_log_iff_exp_le (div_pos hxp htr)).mpr
    have h := le_expHi _ hcut
    push_cast at h
    apply h.trans ((le_div_iff₀ htr).mpr ?_)
    exact_mod_cast hxg
  have h := harmonic_block_error htr hxr
  have rg : (3:ℝ) ≤ r.g := by exact_mod_cast hg
  exact ⟨hxr,by simpa,by linarith [one_div_pos.mpr htr],by linarith,hl',by linarith [(abs_le.mp h).1]⟩

theorem left_bound {r : Row} (ok : r.Geometry) (he : r.Edges) : leftBound r.t r.x ≤ Real.exp (r.a:ℝ) := by
  obtain ⟨_,_,_,hsize,hl,_⟩ := geometry_bounds ok
  obtain ⟨ht,_,_,_,_,_,_,_,_,_,_,_,_,hroot,hpow⟩ := ok
  obtain ⟨_,_,_,_,_,edge,_⟩ := he
  have htr : 1 ≤ (r.t:ℝ) := by exact_mod_cast (by omega : 1 ≤ r.t)
  have tp : 0 < (r.t:ℝ) := by linarith
  have lg := Real.log_nonneg htr
  have rr : (0:ℝ) ≤ r.root := by exact_mod_cast hroot
  have bound : ((r.t:ℝ)/3.14)^(1/4:ℝ) ≤ (r.root:ℝ) := by
    have pow := lift_le hpow
    push_cast at pow
    have le : (r.t:ℝ)/3.14 ≤ (r.root:ℝ)^4 := (div_le_iff₀ (by norm_num)).mpr (by linarith only [pow])
    have h := Real.rpow_le_rpow (by positivity) le (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul rr] at h
    norm_num at h ⊢
    exact h
  have l2 : Real.log (2*(r.t:ℝ)) ≤ (r.l:ℝ)+0.693148 := by
    rw [Real.log_mul (by norm_num) tp.ne']
    linarith [Real.log_two_lt_d9]
  have z' : leftZ r.t ≤ (r.z:ℝ) := by
    unfold leftZ z
    push_cast
    apply max_le_max le_rfl
    exact mul_le_mul (mul_le_mul_of_nonneg_left bound (by norm_num)) l2
      (Real.log_nonneg (by linarith)) (by positivity)
  have eq : leftBound r.t r.x ≤
      4.5*(r.z:ℝ)^2*(1.773*r.t*(1+1.5*(r.l:ℝ))+6.285*r.x)+2.508*r.t := by
    unfold leftBound
    have zn : 0 ≤ leftZ r.t := (by norm_num : (0:ℝ) ≤ 106).trans (le_max_left ..)
    gcongr
    linarith
  apply eq.trans (le_trans _ (expLo_le _))
  have h := lift_le edge
  push_cast at h
  exact h

theorem right_bound {r : Row} (ok : r.Geometry) (edges : r.Edges) :
    rightBound r.t r.x r.b ≤ Real.exp (r.c:ℝ) := by
  obtain ⟨hTX,_,_,size,hl,den⟩ := geometry_bounds ok
  obtain ⟨ht,_,_,hb,_,_,_,_,hg,_,_,_,_,_,_⟩ := ok
  obtain ⟨hu,he,hcut,hu',he',_,hc⟩ := edges
  let T : ℝ := r.t
  let X : ℝ := r.x
  let b : ℝ := r.b
  let D := H X-H T
  let Q := r.t/100
  let g : ℝ := r.g
  have tp : 0 < T := by dsimp [T]; exact_mod_cast (by omega : 0 < r.t)
  have bp : 0 < b := by dsimp [b]; exact_mod_cast hb
  have gp : 0 < g := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (lift_le hg)
  have dg : g ≤ D := den
  have dp : 0 < D := gp.trans_le dg
  have up : (0:ℝ) ≤ r.u := by exact_mod_cast hu
  have ep : (0:ℝ) ≤ r.e := by exact_mod_cast he
  have ζp : 0 < 1+1/b := by positivity
  have hu2 : (1+1/b)*Real.exp (b*(Real.log X+9))/D-1 ≤ (r.u:ℝ)^2 := by
    have h := le_expHi _ hcut
    push_cast at h
    have mono : b*(Real.log X+9) ≤ (r.b:ℝ)*(1.5*(r.l:ℝ)+9) := by
      apply mul_le_mul_of_nonneg_left _ bp.le
      dsimp [X]; linarith
    have ratio : (1+1/b)*Real.exp (b*(Real.log X+9)) ≤ ((r.u:ℝ)^2+1)*D := by
      calc
        _ ≤ (1+1/b)*(expHi (r.b*(1.5*r.l+9)):ℝ) :=
          mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr mono).trans h) ζp.le
        _ ≤ ((r.u:ℝ)^2+1)*g := by
          have h := lift_le hu'
          push_cast at h
          exact h
        _ ≤ _ := mul_le_mul_of_nonneg_left dg (by positivity)
    linarith [(div_le_iff₀ dp).mpr ratio]
  have ru := (Real.sqrt_le_iff).mpr ⟨up,hu2⟩
  have qt : (Q:ℝ) ≤ T/100 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    dsimp [Q,T]
    exact_mod_cast (Nat.div_mul_le_self r.t 100)
  have qt' : (Q:ℝ) ≤ T := qt.trans (by linarith)
  have qp : 0 < (Q:ℝ) := by dsimp [Q]; exact_mod_cast (by omega : 0 < r.t/100)
  have har : (harmonic Q:ℝ) ≤ 1+(r.l:ℝ) :=
    (harmonic_le_one_add_log Q).trans (add_le_add_right ((Real.log_le_log qp qt').trans hl) 1)
  have h02 : 2*(Q:ℝ)/(T*D) ≤ 0.02/g := by
    rw [div_le_div_iff₀ (mul_pos tp dp) gp]
    nlinarith only [mul_le_mul_of_nonneg_right qt gp.le,mul_le_mul_of_nonneg_left dg tp.le]
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(Q:ℝ)/(T*D)) h02 2
  have ub : (1+1/b)*(2*(Q:ℝ)/(T*D))^2*(harmonic Q:ℝ) ≤ (r.e:ℝ)^2 := by
    calc
      _ ≤ (1+1/b)*(0.02/g)^2*(1+(r.l:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left sq ζp.le) har (by unfold harmonic; positivity) (by positivity)
      _ ≤ _ := by
        have h : (1+1/b)*0.02^2*(1+(r.l:ℝ)) ≤ ((r.e:ℝ)*g)^2 := by
          have h := lift_le he'
          push_cast at h
          exact h
        rw [div_pow]
        rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos gp)]
        simpa only [mul_pow] using h
  have re := (Real.sqrt_le_iff).mpr ⟨ep,ub⟩
  have lon : longBound T X Q b ≤ ((r.u:ℝ)+r.e)^2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add ru re) 2
  have short : 12*1.01^2/D^2 ≤ 12*1.01^2/g^2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos gp) (pow_le_pow_left₀ gp.le dg 2)
  apply le_trans _ (le_trans (show 7.539*((r.u:ℝ)+r.e)^2+1.254*(12*1.01^2/g^2) ≤ (expLo r.c:ℝ) by have h := lift_le hc; push_cast at h; exact h) (expLo_le _))
  unfold rightBound
  exact add_le_add (mul_le_mul_of_nonneg_left lon (by norm_num)) (mul_le_mul_of_nonneg_left short (by norm_num))

end Band2500.Cert.Row

namespace Band2500.Cert.Row

open Real Complex
open StageTwoBand.Row28 (H)

theorem sound {r : Row} (geo : r.Geometry) (edge : r.Edges) (mass : r.Mass)
    (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ (r.t:ℝ) ∧ riemannZeta z = 0) :
    (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))) ≤ (r.cap:ℝ)/1e18 := by
  obtain ⟨hTX,hfloor,hlog,hsize,hl,den⟩ := geometry_bounds geo
  have original := geo
  obtain ⟨ht,_,_,hb,hb',hd,hm,hm',hg,h3,_,_,_,_,_⟩ := geo
  obtain ⟨hI,hA,hB,hsum⟩ := mass
  have ht' : (1000:ℝ) ≤ r.t := by exact_mod_cast (by omega : 1000 ≤ r.t)
  have tp : (0:ℝ) < r.t := by linarith
  have bp : (0:ℝ) < r.b := by exact_mod_cast hb
  have dp : (0:ℝ) < r.d := by exact_mod_cast hd
  have line : (0.964:ℝ) ≤ r.m ∧ (r.m:ℝ) < 1 := ⟨by have h := lift_le hm; push_cast at h; exact h,by exact_mod_cast hm'⟩
  have gp : (0:ℝ) < H r.x-H r.t := (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (lift_le hg)).trans_le den
  have lp : (0:ℝ) < leftBound r.t r.x := by
    have logx := Real.log_nonneg (by linarith : 1 ≤ (r.x:ℝ))
    unfold leftBound; positivity
  have rp : (0:ℝ) < rightBound r.t r.x r.b := by
    have h : 0 ≤ longBound r.t r.x (r.t/100) r.b := sq_nonneg _
    unfold rightBound
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) h) (by positivity)
  have p : 0 ≤ (r.θ:ℝ) ∧ (r.θ:ℝ) ≤ 1 := by
    have eq : (r.θ:ℝ) = (1+(r.b:ℝ)/2-r.m)/((1+(r.b:ℝ))/2) := by unfold θ m; push_cast; ring
    rw [eq]
    constructor
    · apply div_nonneg <;> linarith [line.2]
    · apply (div_le_one (by linarith)).mpr; linarith [line.1]
  have logL := (Real.log_le_iff_le_exp lp).mpr (left_bound original edge)
  have logR := (Real.log_le_iff_le_exp rp).mpr (right_bound original edge)
  have cap : energyCap r.t r.x r.m r.b ≤ 1.651*(expHi r.interp:ℝ) := by
    have eq : (1+(r.b:ℝ)/2-r.m)/(1+(r.b:ℝ)/2-1/2) = (r.θ:ℝ) := by unfold m θ; push_cast; ring
    dsimp only [energyCap]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (le_expHi _ hI)
    apply Real.exp_le_exp.mpr
    unfold interp
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left logL p.1) (mul_le_mul_of_nonneg_left logR (sub_nonneg.mpr p.2))
  have hmom := littlewood_moment ht hTX hfloor hlog hsize line bp (by exact_mod_cast hb') S
    (fun z hz => ⟨(hs z hz).2.1,by linarith [(hs z hz).2.2.1],(hs z hz).2.2.2.1⟩)
  have hJ : (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*max (z.re-(1-(r.gap:ℝ)-r.d)) 0) ≤ (r.j:ℝ) := by
    have eq : (r.m:ℝ) = 1-(r.gap:ℝ)-r.d := by unfold m; push_cast; rfl
    rw [← eq]
    apply hmom.trans
    unfold j
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add_left (add_le_add cap (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))) 60
  have zeros (z : ℂ) (hz : z ∈ S) : z.re ≤ 1-(r.gap:ℝ) := by
    obtain ⟨h0,h1,hγ,htz,hzeta⟩ := hs z hz
    have pos : 0 < z.im := by linarith
    have lg : 2.4 < Real.log z.im := by
      apply (Real.lt_log_iff_exp_lt pos).mpr
      have h : Real.exp 3 < 27 := by
        rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (3:ℕ) ≠ 0)).trans_le (by norm_num)
      linarith [Real.exp_lt_exp.mpr (by norm_num : (2.4:ℝ) < 3)]
    have high := high_gap h0 h1 hzeta (by rw [abs_of_pos pos]; exact hγ.le)
    rw [abs_of_pos pos] at high
    have low : 1/(6.36*((r.l:ℝ)-2.4)) ≤ 1/(6.36*(Real.log z.im-2.4)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [Real.log_le_log pos htz])
    unfold gap; push_cast
    linarith
  have count := positive_count ht' S (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1,by linarith [(hs z hz).2.2.1],(hs z hz).2.2.2⟩)
  have count' : (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)) ≤ 0.22*r.t*(r.l:ℝ) :=
    count.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have bound := StageTwoBand.mass_of_horizontal_moment S _ _ (by norm_num : (0:ℝ) ≤ 2500) dp
    (fun _ _ => Nat.cast_nonneg _) zeros count' hJ
  have jin : 0 ≤ (r.j:ℝ) := (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))).trans hJ
  have lpos : (0:ℝ) ≤ r.l := (Real.log_nonneg (by linarith : (1:ℝ) ≤ r.t)).trans hl
  have ea := le_expHi _ hA
  have eb := le_expHi _ hB
  push_cast at ea eb
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_left ea (by positivity))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right eb dp.le) jin)).trans ?_)
  have h := lift_le hsum
  push_cast at h
  exact h

end Band2500.Cert.Row

namespace Band2500.Cert

def schedule : Fin 13 → Row := ![row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13]

theorem schedule_valid (i : Fin 13) : (schedule i).Geometry ∧ (schedule i).Edges ∧ (schedule i).Mass := by
  fin_cases i
  · exact row1_ok
  · exact row2_ok
  · exact row3_ok
  · exact row4_ok
  · exact row5_ok
  · exact row6_ok
  · exact row7_ok
  · exact row8_ok
  · exact row9_ok
  · exact row10_ok
  · exact row11_ok
  · exact row12_ok
  · exact row13_ok


end Band2500.Cert

namespace Band2500

open Real Complex

theorem shell_mass (i : Fin 13) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧
      z.im ≤ ((shellHeights[(i:ℕ)+1]?.getD 0 : ℕ):ℝ) ∧ riemannZeta z = 0) :
    (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))) ≤
      (shellCap ((i:ℕ)+1):ℝ) := by
  let r := Cert.schedule i
  have height : r.t = shellHeights[(i:ℕ)+1]?.getD 0 := by fin_cases i <;> rfl
  have cap : (r.cap:ℚ)/1e18 = shellCap ((i:ℕ)+1) := by fin_cases i <;> rfl
  obtain ⟨g,e,m⟩ := Cert.schedule_valid i
  rw [← height] at hs
  rw [← cap]
  push_cast
  exact Cert.Row.sound g e m S hs

end Band2500

namespace Band2500

open Real Complex Finset

def heightAt (i : ℕ) := shellHeights[i]?.getD 0

noncomputable def kernel (t : ℝ) : ℝ :=
  let δ : ℝ := 5e-14
  let A := 1+2*δ
  min (2*A/t) (8*A^3/(δ^2*t^3))

theorem kernel_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : kernel b ≤ kernel a := by
  unfold kernel
  apply min_le_min
  · exact div_le_div_of_nonneg_left (by norm_num) ha hab
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 3) (sq_nonneg _)

theorem kernel_height {i : ℕ} (hi : i ≤ 13) : kernel (heightAt i) = (shellWeight i:ℝ) := by
  have h : shellHeights[i]?.getD (10^20) = heightAt i := by interval_cases i <;> rfl
  dsimp only [shellWeight,kernel]
  rw [h]
  push_cast
  rfl

private theorem height_steps (i : Fin 13) : 0 < heightAt i ∧ heightAt i ≤ heightAt ((i:ℕ)+1) := by
  fin_cases i <;> norm_num [heightAt,shellHeights]

private theorem weight_decreases {j : ℕ} (hj : j < 13) : 0 ≤ (shellWeight j:ℝ)-(shellWeight (j+1):ℝ) := by
  obtain ⟨h,h'⟩ := height_steps ⟨j,hj⟩
  rw [← kernel_height (by omega : j ≤ 13),← kernel_height (by omega : j+1 ≤ 13)]
  exact sub_nonneg.mpr (kernel_anti (by exact_mod_cast h) (by exact_mod_cast h'))

private theorem kernel_steps {t : ℝ} (ht : 1000 ≤ t) (n : ℕ) (hn : n ≤ 13) :
    kernel t ≤ (∑ j ∈ range n, if t ≤ heightAt (j+1) then (shellWeight j:ℝ)-(shellWeight (j+1):ℝ) else 0) +
      (shellWeight n:ℝ) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,zero_add]
    rw [← kernel_height (by decide : 0 ≤ 13)]
    exact kernel_anti (by change (0:ℝ)<1000; norm_num) ht
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih (by omega)
    by_cases h : t ≤ heightAt (n+1)
    · rw [ite_eq_left h]; linarith only [prev]
    · rw [ite_eq_right h,add_zero]
      have non : 0 ≤ ∑ j ∈ range n, if t ≤ heightAt (j+1) then (shellWeight j:ℝ)-(shellWeight (j+1):ℝ) else 0 :=
        sum_nonneg fun j hj => by
          have hjn := mem_range.mp hj
          split_ifs
          · exact weight_decreases (j := j) (by omega)
          · exact le_rfl
      have hz := height_steps ⟨n,by omega⟩
      have hp : 0 < heightAt (n+1) := lt_of_lt_of_le hz.1 hz.2
      have bound := kernel_anti (by exact_mod_cast hp : 0 < (heightAt (n+1):ℝ)) (le_of_not_ge h)
      rw [kernel_height hn] at bound
      linarith only [bound,non]

theorem middle_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ (10^20:ℝ) ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))*kernel z.im) < 6.069e-13 := by
  classical
  let a (z : ℂ) := (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))
  let w (j : ℕ) : ℝ := shellWeight j
  let C (j : ℕ) : ℝ := shellCap j
  have ap (z : ℂ) : 0 ≤ a z := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have total : (∑ z ∈ S,a z) ≤ C 13 := by
    apply shell_mass (12 : Fin 13) S
    have eq : ((shellHeights[((12 : Fin 13):ℕ)+1]?.getD 0:ℕ):ℝ) = 10^20 := by norm_num [shellHeights]
    simpa only [eq] using hs
  have prefixCap (j : ℕ) (hj : j ∈ range 13) :
      (∑ z ∈ S, if z.im ≤ heightAt (j+1) then a z else 0) ≤ C (j+1) := by
    rw [← sum_filter]
    apply shell_mass ⟨j,mem_range.mp hj⟩
    intro z hz
    obtain ⟨mem,lt⟩ := mem_filter.mp hz
    exact ⟨(hs z mem).1,(hs z mem).2.1,(hs z mem).2.2.1,lt,(hs z mem).2.2.2.2⟩
  have point (z : ℂ) (hz : z ∈ S) : a z*kernel z.im ≤
      (∑ j ∈ range 13, (w j-w (j+1))*(if z.im ≤ heightAt (j+1) then a z else 0))+w 13*a z := by
    have h := mul_le_mul_of_nonneg_left (kernel_steps (hs z hz).2.2.1.le 13 le_rfl) (ap z)
    rw [mul_add,mul_sum,mul_comm (a z) (shellWeight 13:ℝ)] at h
    apply h.trans_eq
    congr 1
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp [w,mul_comm]
  have bound := sum_le_sum point
  rw [sum_add_distrib,sum_comm] at bound
  simp only [← mul_sum] at bound
  have hW : 0 ≤ w 13 := by change (0:ℝ) ≤ (shellWeight 13:ℝ); exact_mod_cast (by norm_num [shellWeight,shellHeights] : 0 ≤ shellWeight 13)
  have hsum := add_le_add (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (prefixCap j hj) (weight_decreases (mem_range.mp hj))))
    (mul_le_mul_of_nonneg_left total hW)
  apply (bound.trans hsum).trans_lt
  have h : ((∑ j ∈ range 13, (shellWeight j-shellWeight (j+1))*shellCap (j+1)) + shellWeight 13*shellCap 13:ℚ) < 6.069e-13 := middle_budget
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  exact h'

end Band2500

namespace Band2500

open Real Complex Finset

abbrev δ : ℝ := 5e-14
abbrev A : ℝ := 1+2*δ
abbrev V : ℝ := 10^40

noncomputable def term (z : ℂ) :=
  (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-2500*(1-z.re))*kernel z.im

theorem low_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 1000 ∧ riemannZeta z = 0) :
    (∑ z ∈ S,term z) ≤ 1.82e-17 := by
  have count := positive_count (by norm_num : (1000:ℝ) ≤ 1000) S hs
  have logt : Real.log 1000 ≤ 7 := by
    rw [show (1000:ℝ) = 10^3 by norm_num,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_five_lt_d9,Real.log_two_lt_d9]
  have pt (z : ℂ) (hz : z ∈ S) : term z ≤ (analyticOrderNatAt riemannZeta z:ℝ)*(Real.exp (-(2500:ℝ)/55)*(2*A/4)) := by
    obtain ⟨hr,hr1,hi,h100,hz⟩ := hs z hz
    have h := Band2500Aux.zeta_height_gt_four hr hr1 hz
    rw [abs_of_pos hi] at h
    have gap := low_gap hr hr1 hz (by rwa [abs_of_pos hi])
    have e : Real.exp (-2500*(1-z.re)) ≤ Real.exp (-(2500:ℝ)/55) := Real.exp_le_exp.mpr (by linarith only [gap])
    have k := (kernel_anti (by norm_num : (0:ℝ) < 4) h.le).trans (min_le_left _ _)
    unfold term
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul e k (le_min (by positivity) (by positivity) : 0 ≤ kernel z.im) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have bound := sum_le_sum pt
  rw [← sum_mul] at bound
  have ep := Cert.le_expHi (-(2500:ℚ)/55) (by norm_num [Cert.radix])
  push_cast at ep
  have val := Cert.hi_value (-(2500:ℚ)/55) 99999999999983851301460000330853028897668810026014914299380750198 1816944792974609351657257327956650069778801411 (by norm_num [Cert.hiStart,Cert.scale,Cert.radix]) (Cert.blocks 99999998941678898082714043570765866910753526990934851830540191319 99930665915090293937046814057649299961168789661497253532338606233 rfl rfl rfl)
  have num : (0.22*1000*7*(Cert.expHi (-(2500:ℚ)/55)*(2*(1+2*5e-14)/4)):ℚ) ≤ 1.82e-17 := by rw [val]; norm_num [Cert.scale]
  have hnum := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at hnum
  exact bound.trans ((mul_le_mul (count.trans (by linarith only [logt])) (mul_le_mul_of_nonneg_right ep (by norm_num [A,δ]))
    (by positivity) (by norm_num)).trans hnum)

def dyadicT (j : ℕ) : ℚ := 10^20*2^j
def dyadicLog (j : ℕ) : ℚ := 46.06+((j:ℚ)+1)*0.693148
def dyadicGap (j : ℕ) : ℚ := 1/(6.36*(dyadicLog j-2.4))
def dyadicCost (j : ℕ) : ℚ :=
  0.22*dyadicT (j+1)*dyadicLog j * Cert.expHi (-2500*dyadicGap j) *
    (8*(1+2*5e-14)^3/((5e-14)^2*(dyadicT j)^3))

private def dyadicFactor (j : ℕ) : ℚ :=
  (0.44*8*(1+2*5e-14)^3/((5e-14)^2*(10^20)^2))*dyadicLog j*Cert.expHi (-2500*dyadicGap j)

private theorem dyadic_eq (j : ℕ) : dyadicCost j = dyadicFactor j*(1/4)^j := by
  have p : (0:ℚ) < 2^j := by positivity
  have e : (1/4:ℚ)^j = 1/((2:ℚ)^j)^2 := by
    rw [one_div_pow,show (4:ℚ) = 2^2 by norm_num,← pow_mul,← pow_mul,mul_comm (2:ℕ)]
  rw [e,dyadicCost,dyadicT,dyadicT,pow_succ (2:ℚ) j,dyadicFactor]
  field_simp
  ring

private theorem dyadic_factor_mono {i j : ℕ} (hij : i ≤ j) : dyadicFactor i ≤ dyadicFactor j := by
  have hij' : (i:ℚ) ≤ j := by exact_mod_cast hij
  have lg : dyadicLog i ≤ dyadicLog j := by unfold dyadicLog; linarith
  have hp (k : ℕ) : 0 < 6.36*(dyadicLog k-2.4) := by unfold dyadicLog; linarith [Nat.cast_nonneg (α := ℚ) k]
  have hg : dyadicGap j ≤ dyadicGap i := one_div_le_one_div_of_le (hp i) (by linarith only [lg])
  have q : -2500*dyadicGap j < Cert.radix := by
    have h := one_div_pos.mpr (hp j)
    unfold dyadicGap Cert.radix
    norm_num only [Nat.cast_pow,Nat.cast_ofNat]
    linarith
  have ex := Cert.expHi_mono (by linarith only [hg] : -2500*dyadicGap i ≤ -2500*dyadicGap j) q
  have exp_pos : 0 ≤ Cert.expHi (-2500*dyadicGap i) := by
    have h := Cert.le_expHi _ (lt_of_le_of_lt (by linarith only [hg]) q : -2500*dyadicGap i < Cert.radix)
    exact_mod_cast (Real.exp_pos _).le.trans h
  have lj : 0 ≤ dyadicLog j := by unfold dyadicLog; positivity
  unfold dyadicFactor
  exact mul_le_mul (mul_le_mul_of_nonneg_left lg (by norm_num)) ex exp_pos (by positivity)

private theorem dyadic_segment (i n k : ℕ) (hk : i+n ≤ k+1) :
    (∑ j ∈ range n,dyadicCost (i+j)) ≤ dyadicFactor k*(4/3*((1/4)^i-(1/4)^(i+n))) := by
  have geom (m : ℕ) : (∑ j ∈ range m,(1/4:ℚ)^(i+j)) = 4/3*((1/4)^i-(1/4)^(i+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,Nat.add_succ,pow_succ (1/4:ℚ) (i+m)]
      ring
  rw [← geom,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [dyadic_eq]
  exact mul_le_mul_of_nonneg_right (dyadic_factor_mono (by have h := mem_range.mp hj; omega)) (by positivity)

theorem dyadic_budget : (∑ j ∈ range 67,dyadicCost j) < 1.493e-15 := by
  have b0 : (∑ j ∈ range 1,dyadicCost (0+j)) ≤ 93209292699083935/10^32 := by
    apply (dyadic_segment 0 1 0 (by norm_num)).trans
    have h := Cert.hi_value (-2500*dyadicGap 0) 99999999999996851391587325460159794334717176442334007706613069802 14159427670301177660227811589765017525117610750804045214523266 (by norm_num [Cert.hiStart,dyadicGap,dyadicLog,Cert.radix,Cert.scale]) (Cert.blocks 99999999793652799279853945017688527657437923950749416215356986548 99986477744179091737986303504196720188691279586532764002328615318 rfl rfl rfl)
    rw [dyadicFactor,h]
    norm_num [dyadicLog,Cert.scale]
  have b1 : (∑ j ∈ range 2,dyadicCost (1+j)) ≤ 39233373314748814/10^32 := by
    apply (dyadic_segment 1 2 2 (by norm_num)).trans
    have h := Cert.hi_value (-2500*dyadicGap 2) 99999999999996946821327312175577979625728202238464373408278659789 18522598128365022343668433481659242165222065728238686773715435 (by norm_num [Cert.hiStart,dyadicGap,dyadicLog,Cert.radix,Cert.scale]) (Cert.blocks 99999999799906882706913962285641084784790037501704434639111898427 99986887557207898277795942355714916318832464366878058180304399812 rfl rfl rfl)
    rw [dyadicFactor,h]
    norm_num [dyadicLog,Cert.scale]
  have b2 : (∑ j ∈ range 5,dyadicCost (3+j)) ≤ 5131149729500831/10^32 := by
    apply (dyadic_segment 3 5 7 (by norm_num)).trans
    have h := Cert.hi_value (-2500*dyadicGap 7) 99999999999997161870283395355762714049250409462368571074215197452 33930031464757380474263685083878544055554488723607637008577972 (by norm_num [Cert.hiStart,dyadicGap,dyadicLog,Cert.radix,Cert.scale]) (Cert.blocks 99999999814000331065574780242360055653223032706042021488924795853 99987811068595990180052360816477844719870520089950903834589132829 rfl rfl rfl)
    rw [dyadicFactor,h]
    norm_num [dyadicLog,Cert.scale]
  have b3 : (∑ j ∈ range 59,dyadicCost (8+j)) ≤ 337690010299226/10^32 := by
    apply (dyadic_segment 8 59 66 (by norm_num)).trans
    have h := Cert.hi_value (-2500*dyadicGap 66) 99999999999998450063538517175852895573497649017602069243705354464 1274414544027213357995886595825427913120833741304410212734940413 (by norm_num [Cert.hiStart,dyadicGap,dyadicLog,Cert.radix,Cert.scale]) (Cert.blocks 99999999898423364111849914335409973304221803383609052653705559491 99993343295155483015591526056517095353875273239287608949890946544 rfl rfl rfl)
    rw [dyadicFactor,h]
    norm_num [dyadicLog,Cert.scale]
  simp only [zero_add] at b0
  rw [show 67 = 8+59 by rfl,sum_range_add,show 8 = 3+5 by rfl,sum_range_add,
    show 3 = 1+2 by rfl,sum_range_add]
  linarith only [b0,b1,b2,b3]

private theorem dyadic_pos (j : ℕ) : (0:ℝ) < dyadicT j := by unfold dyadicT; push_cast; positivity

private theorem dyadic_log (j : ℕ) : Real.log (dyadicT (j+1):ℝ) ≤ dyadicLog j := by
  unfold dyadicT dyadicLog
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_ten_eq]
  push_cast
  nlinarith [Real.log_five_lt_d9,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)]

theorem dyadic_zero_sum (j : ℕ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (dyadicT j:ℝ) < z.im ∧
      z.im ≤ (dyadicT (j+1):ℝ) ∧ riemannZeta z = 0) : (∑ z ∈ S, term z) ≤ (dyadicCost j:ℝ) := by
  have hbot (i : ℕ) : (1000:ℝ) ≤ dyadicT i := by
    unfold dyadicT; push_cast
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]
  have count := positive_count (hbot (j+1)) S (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1,
    by linarith [(hs z hz).2.2.1,hbot j],(hs z hz).2.2.2⟩)
  have lj := dyadic_log j
  have gap_pos : 0 < dyadicGap j := by
    unfold dyadicGap dyadicLog
    apply one_div_pos.mpr
    apply mul_pos (by norm_num)
    linarith [Nat.cast_nonneg (α := ℚ) j]
  have cut : -2500*dyadicGap j < Cert.radix := by
    have hr : (0:ℚ) < Cert.radix := by norm_num [Cert.radix]
    linarith
  let K : ℝ := 8*A^3/(δ^2*(dyadicT j:ℝ)^3)
  have hpK : 0 ≤ K := by dsimp [K]; positivity [dyadic_pos j]
  let e : ℝ := Cert.expHi (-2500*dyadicGap j)
  have ep := Cert.le_expHi _ cut
  push_cast at ep
  have he : 0 ≤ e := (Real.exp_pos _).le.trans ep
  have pt (z : ℂ) (hz : z ∈ S) : term z ≤ (analyticOrderNatAt riemannZeta z:ℝ)*(e*K) := by
    obtain ⟨h0,h1,hj,hj',hz⟩ := hs z hz
    have hi : 0 < z.im := (dyadic_pos j).trans hj
    have hg := high_gap h0 h1 hz (by rw [abs_of_pos hi]; linarith [hbot j])
    rw [abs_of_pos hi] at hg
    have lg : 2.4 < Real.log z.im := by
      have g : Real.exp 3 < 27 := by
        rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (3:ℕ) ≠ 0)).trans_le (by norm_num)
      exact (Real.lt_log_iff_exp_lt hi).mpr (by linarith [Real.exp_lt_exp.mpr (by norm_num : (2.4:ℝ)<3),hbot j])
    have hjlog := (Real.log_le_log hi hj').trans lj
    have hg' : (dyadicGap j:ℝ) ≤ 1-z.re := by
      unfold dyadicGap; push_cast
      exact (one_div_le_one_div_of_le (by linarith) (by linarith only [hjlog] : 6.36*(Real.log z.im-2.4) ≤ 6.36*((dyadicLog j:ℝ)-2.4))).trans hg
    have ex : Real.exp (-2500*(1-z.re)) ≤ e := (Real.exp_le_exp.mpr (by linarith only [hg'])).trans ep
    have k : kernel z.im ≤ K := (kernel_anti (dyadic_pos j) hj.le).trans (min_le_right _ _)
    unfold term
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ex k (le_min (by positivity) (by positivity) : 0 ≤ kernel z.im) he) (Nat.cast_nonneg _)
  have bound := sum_le_sum pt
  rw [← sum_mul] at bound
  have cnt := count.trans (mul_le_mul_of_nonneg_left lj (mul_nonneg (by norm_num) (dyadic_pos _).le))
  apply bound.trans ((mul_le_mul_of_nonneg_right cnt (mul_nonneg he hpK)).trans_eq ?_)
  unfold dyadicCost
  push_cast
  change _ = 0.22*(dyadicT (j+1):ℝ)*(dyadicLog j:ℝ)*e*K
  ring

theorem high_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (10^20:ℝ) < z.im ∧ z.im ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ S,term z) < 1.493e-15 := by
  classical
  let P (n : ℕ) := S.filter (fun z => z.im ≤ (dyadicT n:ℝ))
  have ind (n : ℕ) : (∑ z ∈ P n,term z) ≤ ∑ j ∈ range n,(dyadicCost j:ℝ) := by
    induction n with
    | zero =>
      have hz : P 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z h
        obtain ⟨hS,ht⟩ := mem_filter.mp h
        have le : z.im ≤ 10^20 := by simpa only [dyadicT,pow_zero,mul_one,Rat.cast_pow,Rat.cast_ofNat] using ht
        exact (not_le_of_gt (hs z hS).2.2.1) le
      simp [hz]
    | succ n ih =>
      let B := (P (n+1)).filter (fun z => (dyadicT n:ℝ) < z.im)
      have hn : (dyadicT n:ℝ) ≤ dyadicT (n+1) := by
        unfold dyadicT; push_cast; rw [pow_succ (2:ℝ) n]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
      have split : P (n+1) = P n ∪ B := by
        ext z; simp only [P,B,mem_filter,mem_union]
        constructor
        · rintro ⟨hS,hnext⟩; by_cases h : z.im ≤ (dyadicT n:ℝ)
          · exact Or.inl ⟨hS,h⟩
          · exact Or.inr ⟨⟨hS,hnext⟩,lt_of_not_ge h⟩
        · rintro (⟨hS,h⟩ | ⟨h,_⟩)
          · exact ⟨hS,h.trans hn⟩
          · exact h
      have dis : Disjoint (P n) B := disjoint_left.mpr fun z h h' =>
        (not_lt_of_ge (mem_filter.mp h).2) (mem_filter.mp h').2
      rw [split,sum_union dis,sum_range_succ]
      apply add_le_add ih (dyadic_zero_sum n B ?_)
      intro z hz
      obtain ⟨hm,lo⟩ := mem_filter.mp hz
      obtain ⟨mem,hi⟩ := mem_filter.mp hm
      exact ⟨(hs z mem).1,(hs z mem).2.1,lo,hi,(hs z mem).2.2.2.2⟩
  have eq : P 67 = S := filter_eq_self.mpr fun z hz => (hs z hz).2.2.2.1.trans
    (by norm_num [V,dyadicT])
  have h := ind 67
  rw [eq] at h
  have u := (Rat.cast_lt (K := ℝ)).mpr dyadic_budget
  push_cast at u
  exact h.trans_lt u

end Band2500

namespace Band2500

open Real Complex Finset
open scoped ComplexConjugate

noncomputable def endpointTerm (ρ : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.exp (-2500 * (1 - ρ.re)) *
    min (A / |ρ.im|) (4 * A^3 / (δ^2 * |ρ.im|^3)))

private theorem kernel_bound {x y : ℝ} {ρ : ℂ} (hx : 0 < x)
    (hL : 2500 ≤ Real.log x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hb : 0 < ρ.re) (hb' : ρ.re < 1) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((y + δ*x + δ*x)^ρ.re / |ρ.im|)
        (4*(y + δ*x + δ*x)^(ρ.re+2) / ((δ*x)^2 * |ρ.im|^3)) ≤
      endpointTerm ρ * x := by
  let e := Real.exp (-2500 * (1 - ρ.re))
  have hA : (1:ℝ) ≤ A := by norm_num [A,δ]
  have hAp : 0 < A := by linarith
  have hs : 0 ≤ y + δ*x + δ*x := by positivity
  have hbase : y + δ*x + δ*x ≤ A*x := by unfold A; linarith
  have hxpow : x ^ ρ.re ≤ e*x := by
    rw [Real.rpow_def_of_pos hx]
    conv_rhs => arg 2; rw [← Real.exp_log hx]
    rw [show e = Real.exp (-2500*(1-ρ.re)) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb'.le)]
  have hpow : (y+δ*x+δ*x)^ρ.re ≤ A*(e*x) := calc
    _ ≤ (A*x)^ρ.re := Real.rpow_le_rpow hs hbase hb.le
    _ = A^ρ.re * x^ρ.re := Real.mul_rpow hAp.le hx.le
    _ ≤ A*(e*x) := mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le hA hb'.le)
      hxpow (Real.rpow_nonneg hx.le _) hAp.le
  have hp2 : (y+δ*x+δ*x)^(ρ.re+2) ≤ A*(e*x)*(A*x)^2 := by
    have hs' : 0 < y+δ*x+δ*x := by positivity
    rw [Real.rpow_add hs', Real.rpow_two]
    exact mul_le_mul hpow (pow_le_pow_left₀ hs hbase 2) (sq_nonneg _)
      (by dsimp [e]; positivity)
  have step1 : (y+δ*x+δ*x)^ρ.re / |ρ.im| ≤ e*x * (A / |ρ.im|) := by
    calc _ ≤ _ := div_le_div_of_nonneg_right hpow (abs_nonneg _)
         _ = _ := by ring
  have step2 : 4*(y+δ*x+δ*x)^(ρ.re+2) / ((δ*x)^2*|ρ.im|^3) ≤
      e*x*(4*A^3/(δ^2*|ρ.im|^3)) := by
    calc _ ≤ (4*(A*(e*x)*(A*x)^2))/((δ*x)^2*|ρ.im|^3) :=
           div_le_div_of_nonneg_right (by linarith only [hp2]) (by positivity)
         _ = _ := by
           by_cases ht : ρ.im = 0
           · simp [ht]
           · field_simp [hx.ne', abs_ne_zero.mpr ht, show δ ≠ 0 by norm_num [δ]]

  have he : 0 ≤ e*x := by dsimp [e]; positivity
  have hm := min_le_min step1 step2
  rw [← mul_min_of_nonneg _ _ he] at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))
  change _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (e * _) * x
  convert hh using 1
  ring

theorem endpoint_double {z : ℂ} (hz : 0 ≤ z.im) : 2*endpointTerm z = term z := by
  unfold endpointTerm term kernel
  rw [abs_of_nonneg hz]
  have h : (2:ℝ)*min (A/z.im) (4*A^3/(δ^2*z.im^3)) = min (2*A/z.im) (8*A^3/(δ^2*z.im^3)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  change _ = _*(Real.exp _)*min (2*A/z.im) (8*A^3/(δ^2*z.im^3))
  rw [← h]
  ring

theorem endpoint_sum (Z : Finset ℂ)
    (hZ : ∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ Z, endpointTerm z) ≤ 1.82e-17+6.069e-13+1.493e-15 := by
  classical
  let Zpos : Finset ℂ := Z.filter (fun ρ => 0 < ρ.im)
  let Zneg : Finset ℂ := Z.filter (fun ρ => ρ.im < 0)
  have hZ_split : ∑ ρ ∈ Z, endpointTerm ρ = 2 * ∑ ρ ∈ Zpos, endpointTerm ρ := by
    have hdisj : Disjoint Zpos Zneg := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    have hunion : Z = Zpos ∪ Zneg := by
      ext ρ
      simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
        have h4 := Band2500Aux.zeta_height_gt_four h0 h1 hz
        rcases lt_or_gt_of_ne (show ρ.im ≠ 0 by intro he; rw [he, abs_zero] at h4; linarith) with hn | hp
        · exact Or.inr ⟨hρ, hn⟩
        · exact Or.inl ⟨hρ, hp⟩
      · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
    have hneg_eq : ∑ ρ ∈ Zneg, endpointTerm ρ = ∑ ρ ∈ Zpos, endpointTerm ρ := by
      refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Zneg, Zpos, Finset.mem_filter] at hρ ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1
        refine ⟨(hZ (conj ρ)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hρ.2⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro a _ b _ hab; simpa using congrArg conj hab
      · intro b hb
        simp only [Zneg, Zpos, Finset.mem_filter] at hb ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ b).mp hb.1
        refine ⟨conj b, ⟨(hZ (conj b)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hb.2⟩, Complex.conj_conj b⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro ρ hρ
        simp only [Zneg, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, -, -⟩ := (hZ ρ).mp hρ.1
        dsimp [endpointTerm]
        rw [Band2500Aux.analyticOrderNatAt_zeta_conj h1]
        simp only [abs_neg]
    rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
  let Zlow := Zpos.filter (fun ρ => ρ.im ≤ 1000)
  let Zmid := Zpos.filter (fun ρ => 1000 < ρ.im ∧ ρ.im ≤ (10^20:ℝ))
  let Zhi := Zpos.filter (fun ρ => (10^20:ℝ) < ρ.im)
  have hZpos_split : ∑ ρ ∈ Zpos, term ρ =
      (∑ ρ ∈ Zlow, term ρ) + (∑ ρ ∈ Zmid, term ρ) + (∑ ρ ∈ Zhi, term ρ) := by
    have hd1 : Disjoint Zlow Zmid := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith [h2.1]
    have hd2 : Disjoint (Zlow ∪ Zmid) Zhi := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> linarith [(by norm_num : (1000:ℝ) < 10^20), h2.2]
    have hu : Zpos = (Zlow ∪ Zmid) ∪ Zhi := by
      ext ρ
      simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        by_cases h1 : ρ.im ≤ 1000
        · exact Or.inl (Or.inl ⟨hρ, h1⟩)
        · by_cases h2 : ρ.im ≤ (10^20:ℝ)
          · exact Or.inl (Or.inr ⟨hρ, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hρ, lt_of_not_ge h2⟩
      · rintro ((⟨hρ, _⟩ | ⟨hρ, _⟩) | ⟨hρ, _⟩) <;> exact hρ
    rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have low := low_zero_sum Zlow (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,pos⟩ := mem_filter.mp hp
    exact ⟨((hZ z).mp mem).1,((hZ z).mp mem).2.1,pos,hi,((hZ z).mp mem).2.2.2⟩)
  have mid := middle_zero_sum Zmid (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,_⟩ := mem_filter.mp hp
    exact ⟨((hZ z).mp mem).1,((hZ z).mp mem).2.1,hi.1,hi.2,((hZ z).mp mem).2.2.2⟩)
  have high := high_zero_sum Zhi (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,pos⟩ := mem_filter.mp hp
    obtain ⟨h0,h1,ht,hzeta⟩ := (hZ z).mp mem
    exact ⟨h0,h1,hi,(abs_of_pos pos ▸ ht),hzeta⟩)
  change (∑ z ∈ Zmid,term z) < _ at mid
  rw [hZ_split,mul_sum,sum_congr rfl (fun z hz => endpoint_double (mem_filter.mp hz).2.le),hZpos_split]
  linarith only [low,mid,high]

theorem psi_band_certified_budget :
    ∀ x1 : ℝ, Real.exp (2500:ℝ) ≤ x1 → x1 ≤ Real.exp (3000:ℝ) →
      |Chebyshev.psi x1-x1| ≤ 6.584112000008e-13*x1 := by
  intro x hx _
  have hx0 := (Real.exp_pos _).trans_le hx
  have hlo : 2500 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have logV : Real.log V ≤ 93 := by
    rw [show V = (10:ℝ)^40 from rfl,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have xx : 10^42 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hx0).mp
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  let h := δ*x
  have hh : 0 < h := by dsimp [h,δ]; positivity
  have bound (y : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
      |ThetaTail.smoothedPsi y h-(y+h)| ≤ (8e-25+1.82e-17+6.069e-13+1.493e-15)*x := by
    obtain ⟨Z,hZ,hE⟩ := ThetaTail.smoothed_explicit_bound hy hh (by norm_num [V] : 3 ≤ V)
    have z := endpoint_sum Z hZ
    have sum := sum_le_sum (s := Z) (fun ρ hρ => kernel_bound hx0 hlo (by linarith : 0 ≤ y) hyx
      ((hZ ρ).mp hρ).1 ((hZ ρ).mp hρ).2.1)
    rw [← sum_mul] at sum
    have size : y+h+h ≤ A*x := by dsimp [h,A]; linarith
    have sq := pow_le_pow_left₀ (by linarith : 0 ≤ y+h+h) size 2
    have prod := mul_le_mul sq (show Real.log V+5 ≤ 98 by linarith)
      (show 0 ≤ Real.log V+5 by have h := Real.log_nonneg (by norm_num [V] : 1 ≤ V); linarith) (sq_nonneg _)
    have trunc : 2*(2*(y+h+h)^2*(Real.log V+5)/V+4*(y+h+h))/h ≤ 8e-25*x := by
      rw [div_le_iff₀ hh]
      have div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ) ≤ 2)) (by norm_num [V] : 0 ≤ V)
      have xx' := mul_le_mul_of_nonneg_right xx hx0.le
      dsimp [h,A,δ,V] at size div ⊢
      nlinarith only [div,size,xx',sq_nonneg x]
    exact (hE.trans (add_le_add trunc (sum.trans (mul_le_mul_of_nonneg_right z hx0.le)))).trans_eq (by ring)
  have hylo : 2 ≤ x-2*h := by dsimp [h,δ]; linarith
  have u := (abs_le.mp (bound x (by linarith) le_rfl)).2
  have l := (abs_le.mp (bound (x-2*h) hylo (by linarith))).1
  have upper := (ThetaTail.smoothed_sandwich x hh).1
  have lower := (ThetaTail.smoothed_sandwich (x-2*h) hh).2
  rw [show x-2*h+h+h=x by ring] at lower
  dsimp only [h,δ] at u l upper lower
  exact abs_le.mpr ⟨by linarith only [l,lower],by linarith only [u,upper]⟩

theorem psi_band_2500_3000 :
    ∀ x1 : ℝ, Real.exp (2500:ℝ) ≤ x1 → x1 ≤ Real.exp (3000:ℝ) →
      |Chebyshev.psi x1-x1| < 9.06304e-13*x1 := by
  intro x lo hi
  exact (psi_band_certified_budget x lo hi).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) ((Real.exp_pos _).trans_le lo))

theorem psi_upper_2500_3000 (x : ℝ) (lo : Real.exp 2500 ≤ x) (hi : x ≤ Real.exp 3000) :
    Chebyshev.psi x-x < 9.06304e-13*x :=
  (abs_lt.mp (psi_band_2500_3000 x lo hi)).2

theorem psi_lower_2500_3000 (x : ℝ) (lo : Real.exp 2500 ≤ x) (hi : x ≤ Real.exp 3000) :
    x-Chebyshev.psi x < 9.06304e-13*x := by
  linarith only [(abs_lt.mp (psi_band_2500_3000 x lo hi)).1]

end Band2500


theorem Conjectures.Cuts.Taskba2e9555edc3d1d751a6a3d5 :
    ∀ (x1 : ℝ), Real.exp (2500 : ℝ) ≤ x1 → x1 ≤ Real.exp (3000 : ℝ) →
      Chebyshev.psi x1 - x1 < 906304e-18 * x1 := by
  intro x1 hlo hhi
  have h := Band2500.psi_upper_2500_3000 x1 hlo hhi
  have heq : (9.06304e-13 : ℝ) = 906304e-18 := by norm_num
  simpa only [heq] using h

-- Verified clean-room submission for Band2500 upper psi bound
