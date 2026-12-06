import Goldbach.SieveRange4Defs
import Goldbach.SieveRange3MeanCertAuxQuadrature

/-! Stage 4, module C: the six-layer density `sr4F` at `t = 1/7` on `[1/7, 1]`: continuity, bounds,
the initial segment, the delay equation and the Lipschitz/curvature constants on the residual range
`[428/1001, 1]`.  Parameterized copy of `SieveRange3MeanCertAuxDensity`; the constants `7`, `49`,
`686` are now equalities at `t = 1/7` (`7 t = 1`, `49 t² = 1`, `686 t³ = 2`), so strict
inequalities of the stage-3 proofs are replaced by `≤`. -/

namespace Goldbach.SieveRange4MeanCert

open Set Filter MeasureTheory
open scoped Interval Topology
open Goldbach.SieveRange3MeanCert (abs_sub_le_of_hasDerivAt linear_error trapezoid_error)

noncomputable section

local notation "θ" => sr4Theta

abbrev residualLo : ℝ := 428 / 1001

private lemma theta_pos : 0 < θ := by norm_num [sr4Theta]

private lemma omega_extend (h : sr3_delay) {a b : ℝ} (ha : 2 ≤ a) (hab : b ≤ a+1) (hb : b ≤ 7)
    (hprev : ∀ u ∈ Icc 1 a, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1) :
    ∀ u ∈ Icc 1 b, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 := by
  intro u hu
  by_cases hle : u ≤ a
  · exact hprev u ⟨hu.1, hle⟩
  have hu₂ : 2 ≤ u := ha.trans (le_of_not_ge hle)
  have h' := h.2.2.1 u ⟨hu₂, hu.2.trans hb⟩
  have hinterval : (1 : ℝ) ≤ u-1 := by linarith only [hu₂]
  have hc : ContinuousOn sr3Omega (Icc 1 (u-1)) :=
    h.1.mono (Icc_subset_Icc le_rfl (by linarith only [hu.2, hb]))
  have hbound (v : ℝ) (hv : v ∈ Icc 1 (u-1)) : 0 ≤ sr3Omega v ∧ sr3Omega v ≤ 1 :=
    hprev v ⟨hv.1, by linarith only [hv.2, hu.2, hab]⟩
  have hlo := intervalIntegral.integral_nonneg (μ := volume) hinterval (fun v hv => (hbound v hv).1)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) hinterval (hc.intervalIntegrable_of_Icc hinterval)
    (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun v hv => (hbound v hv).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhi
  have hu₀ : 0 < u := by linarith only [hu₂]
  constructor
  · apply (mul_le_mul_iff_of_pos_left hu₀).mp
    rw [mul_zero]
    linarith only [h', hlo]
  · apply (mul_le_mul_iff_of_pos_left hu₀).mp
    rw [mul_one]
    linarith only [h', hhi]

private lemma omega_bounds (h : sr3_delay) : ∀ u ∈ Icc 1 7, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 := by
  have h₂ (u : ℝ) (hu : u ∈ Icc 1 2) : 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 := by
    rw [h.2.1 u hu]
    have hu₀ : 0 < u := zero_lt_one.trans_le hu.1
    exact ⟨by positivity, (div_le_iff₀ hu₀).2 (by simpa using hu.1)⟩
  have h₃ : ∀ u ∈ Icc 1 3, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 :=
    omega_extend h (a := 2) le_rfl (by norm_num) (by norm_num) h₂
  have h₄ : ∀ u ∈ Icc 1 4, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 :=
    omega_extend h (a := 3) (by norm_num) (by norm_num) (by norm_num) h₃
  have h₅ : ∀ u ∈ Icc 1 5, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 :=
    omega_extend h (a := 4) (by norm_num) (by norm_num) (by norm_num) h₄
  have h₆ : ∀ u ∈ Icc 1 6, 0 ≤ sr3Omega u ∧ sr3Omega u ≤ 1 :=
    omega_extend h (a := 5) (by norm_num) (by norm_num) (by norm_num) h₅
  exact omega_extend h (a := 6) (by norm_num) (by norm_num) (by norm_num) h₆

private lemma rescaled_mem {s : ℝ} (hs : s ∈ Icc θ 1) : s / θ ∈ Icc (1 : ℝ) 7 :=
  ⟨(le_div_iff₀ theta_pos).2 (by simpa using hs.1),
    (div_le_iff₀ theta_pos).2 (hs.2.trans (by norm_num [sr4Theta]))⟩

lemma density_continuous (h : sr3_delay) : ContinuousOn sr4F (Icc θ 1) :=
  (h.1.comp (continuous_id.div_const θ).continuousOn (fun _ => rescaled_mem)).div_const θ

lemma density_bounds (h : sr3_delay) {s : ℝ} (hs : s ∈ Icc θ 1) :
    0 ≤ sr4F s ∧ sr4F s ≤ 7 := by
  have ⟨hlo, hhi⟩ := omega_bounds h _ (rescaled_mem hs)
  exact ⟨div_nonneg hlo theta_pos.le, (div_le_iff₀ theta_pos).2 (hhi.trans (by norm_num [sr4Theta]))⟩

lemma density_initial (h : sr3_delay) {s : ℝ} (hs : s ∈ Icc θ (2*θ)) : sr4F s = 1/s := by
  have hu : s/θ ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ theta_pos).2 (by simpa using hs.1), (div_le_iff₀ theta_pos).2 hs.2⟩
  rw [sr4F, h.2.1 _ hu]
  field_simp [theta_pos.ne', (theta_pos.trans_le hs.1).ne']

private lemma weighted_derivative (h : sr3_delay) {s : ℝ} (hs : s ∈ Ioo (2*θ) 1) :
    HasDerivAt (fun v => v * sr4F v) (sr4F (s-θ)) s := by
  have hu : s/θ ∈ Ioo (2 : ℝ) 7 :=
    ⟨(lt_div_iff₀ theta_pos).2 hs.1, (div_lt_iff₀ theta_pos).2 (hs.2.trans_le (by norm_num [sr4Theta]))⟩
  have hcomp := (h.2.2.2 _ hu).comp s ((hasDerivAt_id s).div_const θ)
  have hfun : (fun u => u * sr3Omega u) ∘ (fun v : ℝ => id v / θ) = (fun v => v * sr4F v) := by
    ext v
    simp only [Function.comp_apply, id_eq, sr4F]
    ring
  have harg : (s-θ)/θ = s/θ-1 := by field_simp [theta_pos.ne']
  rw [hfun] at hcomp
  simpa only [sr4F, harg, div_eq_mul_inv, one_mul] using hcomp

lemma density_step (h : sr3_delay) {a b : ℝ} (ha : 2*θ ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b * sr4F b = a * sr4F a + ∫ v in (a-θ)..(b-θ), sr4F v := by
  have hc := density_continuous h
  have hab' : a-θ ≤ b-θ := sub_le_sub_right hab _
  have ha' : θ ≤ a-θ := by linarith only [ha]
  have hb' : b-θ ≤ 1 := by linarith only [hb, theta_pos]
  have hI : IntervalIntegrable sr4F volume (a-θ) (b-θ) :=
    (hc.mono (Icc_subset_Icc ha' hb')).intervalIntegrable_of_Icc hab'
  have hC : ContinuousOn (fun v => (v+θ) * sr4F (v+θ)) (Icc (a-θ) (b-θ)) := by
    refine (continuous_id.add continuous_const).continuousOn.mul
      (hc.comp (continuous_id.add continuous_const).continuousOn ?_)
    intro v hv
    exact ⟨by linarith only [hv.1, ha, theta_pos], by linarith only [hv.2, hb]⟩
  have hD (v : ℝ) (hv : v ∈ Ioo (a-θ) (b-θ)) :
      HasDerivAt (fun w => (w+θ) * sr4F (w+θ)) (sr4F v) v := by
    have hp : v+θ ∈ Ioo (2*θ) 1 :=
      ⟨by linarith only [hv.1, ha], by linarith only [hv.2, hb]⟩
    simpa only [Function.comp_def, id_eq, mul_one, add_sub_cancel_right] using
      (weighted_derivative h hp).comp v ((hasDerivAt_id v).add_const θ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' hC hD hI
  rw [sub_add_cancel, sub_add_cancel] at hFTC
  linarith only [hFTC]

private def initialSlope (s : ℝ) : ℝ := -(s^2)⁻¹

def delaySlope (s : ℝ) : ℝ := (sr4F (s-θ) - sr4F s) / s

private lemma initial_derivative (h : sr3_delay) {s : ℝ} (hs : s ∈ Ioo θ (2*θ)) :
    HasDerivAt sr4F (initialSlope s) s := by
  have hs₀ := theta_pos.trans hs.1
  apply (((hasDerivAt_id s).inv hs₀.ne').congr_deriv (by simp [initialSlope, div_eq_mul_inv])).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with v hv
  exact (density_initial h (mem_Icc_of_Ioo hv)).trans (one_div _)

private lemma delay_derivative (h : sr3_delay) {s : ℝ} (hs : s ∈ Ioo (2*θ) 1) :
    HasDerivAt sr4F (delaySlope s) s := by
  have hs₀ : 0 < s := by linarith only [hs.1, theta_pos]
  refine (((weighted_derivative h hs).div (hasDerivAt_id s) hs₀.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [delaySlope, id_eq, mul_one]
    field_simp [hs₀.ne']
  · filter_upwards [Ioi_mem_nhds hs₀] with v hv
    exact (mul_div_cancel_left₀ (sr4F v) (mem_Ioi.mp hv).ne').symm

lemma delay_slope_bound (h : sr3_delay) {a s C : ℝ} (ha : 2*θ ≤ a) (hs : s ∈ Icc a 1)
    (hC : 0 ≤ C) (hscale : 7 ≤ C*a) : |delaySlope s| ≤ C := by
  have hs₀ : 0 < s := by linarith only [ha, hs.1, theta_pos]
  have h₁ := density_bounds h (s := s) ⟨by linarith only [ha, hs.1, theta_pos], hs.2⟩
  have h₂ := density_bounds h (s := s-θ)
    ⟨by linarith only [ha, hs.1], by linarith only [hs.2, theta_pos]⟩
  rw [delaySlope, abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
  exact (abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩).trans
    (hscale.trans (mul_le_mul_of_nonneg_left hs.1 hC))

private lemma density_lip_initial (h : sr3_delay) {a C x y : ℝ} (ha : θ ≤ a) (hC : 0 ≤ C)
    (hscale : 1 ≤ C*a^2) (hx : x ∈ Icc a (2*θ)) (hy : y ∈ Icc a (2*θ)) :
    |sr4F x - sr4F y| ≤ C * |x-y| := by
  refine abs_sub_le_of_hasDerivAt ((density_continuous h).mono (Icc_subset_Icc ha (by norm_num [sr4Theta])))
    (fun u hu => initial_derivative h ⟨ha.trans_lt hu.1, hu.2⟩) ?_ hx hy
  intro u hu
  have hu₀ := theta_pos.trans_le (ha.trans hu.1.le)
  rw [initialSlope, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg u), ← one_div, div_le_iff₀ (sq_pos_of_pos hu₀)]
  exact hscale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (theta_pos.le.trans ha) hu.1.le 2) hC)

private lemma density_lip_delay (h : sr3_delay) {a C x y : ℝ} (ha : 2*θ ≤ a) (hC : 0 ≤ C)
    (hscale : 7 ≤ C*a) (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1) :
    |sr4F x - sr4F y| ≤ C * |x-y| := by
  refine abs_sub_le_of_hasDerivAt ((density_continuous h).mono
    (Icc_subset_Icc (by linarith only [ha, theta_pos]) le_rfl))
    (fun u hu => delay_derivative h ⟨ha.trans_lt hu.1, hu.2⟩)
    (fun u hu => delay_slope_bound h ha (mem_Icc_of_Ioo hu) hC hscale) hx hy

private lemma density_lip (h : sr3_delay) {a C x y : ℝ} (ha : θ ≤ a) (hC : 0 ≤ C)
    (hinit : 1 ≤ C*a^2) (hdelay : 7 ≤ C*(2*θ)) (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1) :
    |sr4F x - sr4F y| ≤ C * |x-y| := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm (sr4F x) (sr4F y), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hyx)
  by_cases hx₂ : x ≤ 2*θ
  · exact density_lip_initial h ha hC hinit ⟨hx.1, hx₂⟩ ⟨hy.1, hyx.trans hx₂⟩
  by_cases hy₂ : 2*θ ≤ y
  · exact density_lip_delay h le_rfl hC hdelay ⟨hy₂.trans hyx, hx.2⟩ ⟨hy₂, hy.2⟩
  have hx' := le_of_not_ge hx₂
  have hy' := le_of_not_ge hy₂
  have htop : 2*θ ≤ (1 : ℝ) := by norm_num [sr4Theta]
  calc
    |sr4F x - sr4F y| ≤ |sr4F x - sr4F (2*θ)| + |sr4F (2*θ) - sr4F y| := abs_sub_le _ _ _
    _ ≤ C * |x-2*θ| + C * |2*θ-y| := add_le_add
      (density_lip_delay h le_rfl hC hdelay ⟨hx', hx.2⟩ ⟨le_rfl, htop⟩)
      (density_lip_initial h ha hC hinit ⟨hy.1.trans hy', le_rfl⟩ ⟨hy.1, hy'⟩)
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hx'), abs_of_nonneg (sub_nonneg.mpr hy'),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; ring

private lemma delay_slope_lip (h : sr3_delay) {a C D K : ℝ} (ha : 2*θ ≤ a)
    (hC : 0 ≤ C) (hC' : 7 ≤ C*a) (hK : 0 ≤ K) (hscale : D+2*C ≤ K*a)
    (hf : ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1, |sr4F x - sr4F y| ≤ C * |x-y|)
    (hg : ∀ x ∈ Icc (a-θ) 1, ∀ y ∈ Icc (a-θ) 1, |sr4F x - sr4F y| ≤ D * |x-y|)
    {x y : ℝ} (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1) :
    |delaySlope x - delaySlope y| ≤ K * |x-y| := by
  have hx₀ : 0 < x := by linarith only [ha, hx.1, theta_pos]
  have hy₀ : 0 < y := by linarith only [ha, hy.1, theta_pos]
  have hstruct (u : ℝ) (hu : 0 < u) : u * delaySlope u = sr4F (u-θ) - sr4F u := by
    rw [delaySlope, mul_div_cancel₀ _ hu.ne']
  have hdecomp : x * (delaySlope x - delaySlope y) =
      (sr4F (x-θ) - sr4F (y-θ)) - (sr4F x - sr4F y) - (x-y) * delaySlope y := by
    calc
      _ = x * delaySlope x - y * delaySlope y - (x-y) * delaySlope y := by ring
      _ = _ := by rw [hstruct x hx₀, hstruct y hy₀]; ring
  have hx' : x-θ ∈ Icc (a-θ) 1 := ⟨by linarith only [hx.1], by linarith only [hx.2, theta_pos]⟩
  have hy' : y-θ ∈ Icc (a-θ) 1 := ⟨by linarith only [hy.1], by linarith only [hy.2, theta_pos]⟩
  have h₁ := hg _ hx' _ hy'
  rw [show x-θ-(y-θ) = x-y by ring] at h₁
  have h₂ := hf _ hx _ hy
  have h₃ := mul_le_mul_of_nonneg_left (delay_slope_bound h ha hy hC hC') (abs_nonneg (x-y))
  apply (mul_le_mul_iff_right₀ hx₀).mp
  calc
    x * |delaySlope x - delaySlope y| = |x * (delaySlope x - delaySlope y)| := by
      rw [abs_mul, abs_of_pos hx₀]
    _ ≤ (D+2*C) * |x-y| := by
      rw [hdecomp]
      have ht (p q : ℝ) : |p-q| ≤ |p| + |q| := by simpa using (abs_sub_le p 0 q)
      have hsum : |(sr4F (x-θ) - sr4F (y-θ)) - (sr4F x - sr4F y) - (x-y)*delaySlope y| ≤
          |sr4F (x-θ) - sr4F (y-θ)| + |sr4F x - sr4F y| + |x-y| * |delaySlope y| := by
        rw [← abs_mul]
        exact (ht _ _).trans (add_le_add (ht _ _) le_rfl)
      linarith only [hsum, h₁, h₂, h₃]
    _ ≤ (K * x) * |x-y| := mul_le_mul_of_nonneg_right
      (hscale.trans (mul_le_mul_of_nonneg_left hx.1 hK)) (abs_nonneg _)
    _ = _ := by ring

private lemma initial_slope_lip {x y : ℝ} (hx : x ∈ Icc θ (2*θ)) (hy : y ∈ Icc θ (2*θ)) :
    |initialSlope x - initialSlope y| ≤ 686 * |x-y| := by
  have hc : ContinuousOn initialSlope (Icc θ (2*θ)) := by
    refine ((continuous_id.pow 2).continuousOn.inv₀ ?_).neg
    exact fun u hu => pow_ne_zero _ (theta_pos.trans_le hu.1).ne'
  have hd (u : ℝ) (hu : u ∈ Ioo θ (2*θ)) : HasDerivAt initialSlope (2/u^3) u := by
    have hu₀ := theta_pos.trans hu.1
    have hcalc := ((((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu₀.ne')).neg)
    change HasDerivAt (fun x : ℝ => -(x^2)⁻¹) (2/u^3) u
    refine hcalc.congr_deriv ?_
    norm_num [id]
    field_simp [hu₀.ne']
  refine abs_sub_le_of_hasDerivAt hc hd ?_ hx hy
  intro u hu
  have hu₀ := theta_pos.trans hu.1
  rw [abs_of_nonneg (by positivity : 0 ≤ 2/u^3), div_le_iff₀ (by positivity : 0 < u^3)]
  have hp := pow_le_pow_left₀ theta_pos.le hu.1.le 3
  have h := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 686 by norm_num)
  norm_num [sr4Theta] at h
  linarith only [h]

lemma density_trapezoid (h : sr3_delay) {a b : ℝ} (ha : θ ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hp : b ≤ 2*θ ∨ 2*θ ≤ a) :
    |(∫ v in a..b, sr4F v) - (b-a)/2 * (sr4F a + sr4F b)| ≤ 686/12 * (b-a)^3 := by
  have hc := (density_continuous h).mono (Icc_subset_Icc ha hb)
  rcases hp with hp | hp
  · exact trapezoid_error hab hc (fun u hu => initial_derivative h ⟨ha.trans_lt hu.1, hu.2.trans_le hp⟩)
      (by norm_num) (fun x hx y hy => initial_slope_lip ⟨ha.trans hx.1, hx.2.trans hp⟩
        ⟨ha.trans hy.1, hy.2.trans hp⟩)
  · have hLip (x : ℝ) (hx : x ∈ Icc θ 1) (y : ℝ) (hy : y ∈ Icc θ 1) :
        |sr4F x - sr4F y| ≤ 49 * |x-y| :=
      density_lip h le_rfl (by norm_num) (by norm_num [sr4Theta]) (by norm_num [sr4Theta]) hx hy
    have hθ : 2*θ-θ = θ := by ring
    have hD {x y : ℝ} (hx : x ∈ Icc (2*θ) 1) (hy : y ∈ Icc (2*θ) 1) :
        |delaySlope x - delaySlope y| ≤ 686 * |x-y| :=
      delay_slope_lip h (a := 2*θ) (C := 49) (D := 49) le_rfl
        (by norm_num) (by norm_num [sr4Theta]) (by norm_num) (by norm_num [sr4Theta])
        (fun x hx y hy => hLip x ⟨by linarith only [hx.1, theta_pos], hx.2⟩ y
          ⟨by linarith only [hy.1, theta_pos], hy.2⟩) (by simpa only [hθ] using hLip) hx hy
    exact trapezoid_error hab hc (fun u hu => delay_derivative h ⟨hp.trans_lt hu.1, hu.2.trans_le hb⟩)
      (by norm_num) (fun x hx y hy => hD ⟨hp.trans hx.1, hx.2.trans hb⟩ ⟨hp.trans hy.1, hy.2.trans hb⟩)

lemma residual_lip (h : sr3_delay) {x y : ℝ} (hx : x ∈ Icc residualLo 1) (hy : y ∈ Icc residualLo 1) :
    |sr4F x - sr4F y| ≤ 18 * |x-y| :=
  density_lip_delay h (by norm_num [residualLo, sr4Theta]) (by norm_num) (by norm_num [residualLo]) hx hy

lemma residual_linear_error (h : sr3_delay) {m x : ℝ} (hm : m ∈ Icc residualLo 1)
    (hx : x ∈ Icc residualLo 1) :
    |sr4F x - sr4F m - (x-m) * delaySlope m| ≤ 80 * (x-m)^2 := by
  have hc : ContinuousOn sr4F (Icc residualLo 1) :=
    (density_continuous h).mono (Icc_subset_Icc (by norm_num [residualLo, sr4Theta]) le_rfl)
  have hd (u : ℝ) (hu : u ∈ Ioo residualLo 1) : HasDerivAt sr4F (delaySlope u) u :=
    delay_derivative h ⟨(by norm_num [residualLo, sr4Theta] : 2*θ ≤ residualLo).trans_lt hu.1, hu.2⟩
  have hLip (x : ℝ) (hx : x ∈ Icc residualLo 1) (y : ℝ) (hy : y ∈ Icc residualLo 1) :
      |delaySlope x - delaySlope y| ≤ 160 * |x-y| :=
    delay_slope_lip h (C := 18) (D := 28) (by norm_num [residualLo, sr4Theta])
      (by norm_num) (by norm_num [residualLo]) (by norm_num) (by norm_num [residualLo])
      (fun _ hu _ hv => residual_lip h hu hv)
      (fun _ hu _ hv => density_lip h (by norm_num [residualLo, sr4Theta]) (by norm_num)
        (by norm_num [residualLo, sr4Theta]) (by norm_num [sr4Theta]) hu hv) hx hy
  simpa only [show (160 : ℝ)/2 = 80 by norm_num] using linear_error hc hd (by norm_num) hLip hm hx

end

end Goldbach.SieveRange4MeanCert
