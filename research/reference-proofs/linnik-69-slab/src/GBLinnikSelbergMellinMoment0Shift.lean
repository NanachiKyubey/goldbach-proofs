import GBLinnikSelbergQuarterKernel

open Set MeasureTheory Complex Filter
noncomputable section
namespace GBLinnikSelbergMellinMoment0Shift
set_option maxHeartbeats 1000000
open GBLinnikSelbergMellinIBP

def A : ℝ := 101/1600
def g (v : ℝ) : ℝ := Real.sin (Real.pi*v)^4

lemma centered_le {δ u : ℝ} (hδ : 0≤δ) (hu : u∈Icc (0:ℝ) (1-δ)) :
    ‖f δ u‖ ≤ g (u+δ/2) := by
  have hr : Real.sin (Real.pi*u) * Real.sin (Real.pi*(u+δ)) =
      Real.sin (Real.pi*(u+δ/2))^2 - Real.sin (Real.pi*(δ/2))^2 := by
    rw [Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,
      show 2*(Real.pi*(δ/2))=-(Real.pi*u-Real.pi*(u+δ)) by ring]
    rw [Real.cos_neg,show 2*(Real.pi*(u+δ/2))=Real.pi*u+Real.pi*(u+δ) by ring,Real.cos_sub,Real.cos_add]
    ring
  have h₁ : 0≤Real.sin (Real.pi*u) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
    nlinarith only [mul_le_mul_of_nonneg_left (show u≤1 by linarith [hu.2]) Real.pi_pos.le]
  have h₂ : 0≤Real.sin (Real.pi*(u+δ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (add_nonneg hu.1 hδ))
    nlinarith only [mul_le_mul_of_nonneg_left (show u+δ≤1 by linarith [hu.2]) Real.pi_pos.le]
  rw [f,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_pow,hr]
  unfold g
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul]
  apply pow_le_pow_left₀
  · rw [← hr]; exact mul_nonneg h₁ h₂
  · linarith only [sq_nonneg (Real.sin (Real.pi*(δ/2)))]

private lemma integral_A_le :
    (∫ v in A..1, g v*(v-A)^(-1/2:ℝ)) ≤
      ∫ y in (0:ℝ)..1, 2*g (A+y^2) := by
  let b := Real.sqrt (1-A)
  let w (y : ℝ) := A+y^2
  let H (v : ℝ) := g v*(v-A)^(-1/2:ℝ)
  have hA0 : 0≤A := by norm_num [A]
  have hA1 : A≤1 := by norm_num [A]
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hb1 : b≤1 := by unfold b; simpa using Real.sqrt_le_sqrt (show 1-A≤1 by linarith)
  have hw (y : ℝ) : HasDerivAt w (2*y) y := by
    convert ((hasDerivAt_id y).pow 2).const_add A using 1
    · rfl
    · simp [id]
  have hres := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=b)
    (f:=w) (f':=fun y => 2*y) (g:=H) (by unfold w; fun_prop)
    (fun y _ => hw y) (fun y hy => by simp only [min_eq_left hb0,max_eq_right hb0] at hy; linarith [hy.1])
  have h0 : w 0=A := by simp [w]
  have h1 : w b=1 := by unfold w b; rw [Real.sq_sqrt (by linarith)]; ring
  rw [h0,h1] at hres
  change (∫ v in A..1, H v) ≤ _
  rw [← hres]
  have he : (∫ y in (0:ℝ)..b, (H ∘ w) y * (2*y)) =
      ∫ y in (0:ℝ)..b, 2*g (A+y^2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb0
    intro y hy
    have hy' : 0<y := hy.1
    have hyinv : (y^2)^(-1/2:ℝ)=y⁻¹ := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy'.le]
      norm_num [Real.rpow_neg_one]
    dsimp [Function.comp_def,H,w]
    rw [add_sub_cancel_left,hyinv]
    field_simp
  rw [he]
  apply intervalIntegral.integral_mono_interval le_rfl hb0 hb1
    (.of_forall fun y => by unfold g; positivity)
  exact (by unfold g; fun_prop : Continuous (fun y : ℝ => 2*g (A+y^2))).intervalIntegrable _ _

theorem uniform_of_fixed
    (hFixed : (∫ y in (0:ℝ)..1, 2*g (A+y^2)) ≤ 301/500)
    {δ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤101/800) :
    moment δ (f δ) (-1/2) ≤ 61/100 := by
  let a := δ/2
  let d := A-a
  have ha : 0≤a := by unfold a; linarith
  have haA : a≤A := by unfold a A; linarith
  have hd0 : 0≤d := sub_nonneg.mpr haA
  have hdA : d≤A := by unfold d; linarith
  have hd1 : d≤1-δ := by unfold d a A; linarith
  have hb0 : 0≤1-δ := hd0.trans hd1
  let F (u : ℝ) := ‖f δ u‖ * u^(-1/2:ℝ)
  let H (v : ℝ) := g v*(v-A)^(-1/2:ℝ)
  have hFI (b c : ℝ) : IntervalIntegrable F volume b c := by
    have hf : Continuous (f δ) := by unfold f; fun_prop
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -1/2)).continuousOn_mul hf.norm.continuousOn
  have hHI (b c : ℝ) : IntervalIntegrable H volume b c := by
    have hf : Continuous g := by unfold g; fun_prop
    have hr : IntervalIntegrable (fun u : ℝ => u^(-1/2:ℝ)) volume (b-A) (c-A) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hs := hr.comp_sub_right A (by finiteness)
    rw [sub_add_cancel,sub_add_cancel] at hs
    exact hs.continuousOn_mul hf.continuousOn
  have hsmall : (∫ u in (0:ℝ)..d, F u) ≤ 1/1000 := by
    have hC : 0≤(Real.pi*A)^4 := by positivity
    have hR : IntervalIntegrable (fun u : ℝ => u^(-1/2:ℝ)) volume 0 d :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine (intervalIntegral.integral_mono_on hd0 (hFI _ _) (hR.const_mul ((Real.pi*A)^4)) ?_).trans ?_
    · intro u hu
      have hu' : u∈Icc (0:ℝ) (1-δ) := ⟨hu.1,hu.2.trans hd1⟩
      have hv₀ : 0≤u+a := add_nonneg hu.1 ha
      have hv₂ : u+a≤A := by linarith [hu.2,show d=A-a from rfl]
      have hv : ‖f δ u‖ ≤ (Real.pi*A)^4 := by
        refine (centered_le hδ₀ hu').trans ?_
        unfold g
        have hsin : |Real.sin (Real.pi*(u+a))| ≤ Real.pi*A := by
          refine Real.abs_sin_le_abs.trans ?_
          rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hv₀)]
          exact mul_le_mul_of_nonneg_left hv₂ Real.pi_pos.le
        change Real.sin (Real.pi*(u+a))^4 ≤ _
        rw [← (show Even (4:ℕ) by decide).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 4
      exact mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hu.1 _)
    · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -1/2))]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      have hs : Real.sqrt d≤13/50 := by
        apply (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
        exact hdA.trans (by norm_num [A])
      have hp := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (show 0≤A by norm_num [A])
      have hpow := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (show 0≤A by norm_num [A])) hp 4
      have hh := mul_le_mul hpow (show Real.sqrt d/(1/2:ℝ) ≤ 2*(13/50:ℝ) by linarith)
        (by positivity) (by positivity)
      exact hh.trans (by norm_num [A])
  have hlarge : (∫ u in d..(1-δ), F u) ≤ ∫ y in (0:ℝ)..1, 2*g (A+y^2) := by
    have hshift := intervalIntegral.integral_comp_add_right H (a:=d) (b:=1-δ) a
    have he₀ : d+a=A := by unfold d; ring
    have he₁ : 1-δ+a=1-a := by unfold a; ring
    rw [he₀,he₁] at hshift
    have hI : IntervalIntegrable (fun x => H (x+a)) volume d (1-δ) := by
      have h := (hHI (d+a) (1-δ+a)).comp_add_right a (by finiteness)
      rwa [add_sub_cancel_right,add_sub_cancel_right] at h
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hd1 (hFI _ _) hI ?_).trans ?_
    · intro u hu
      have hu0 : 0≤u := hd0.trans hu.1.le
      have hu' : u∈Icc (0:ℝ) (1-δ) := ⟨hu0,hu.2.le⟩
      have hv : u+a>A := by linarith [hu.1,show d=A-a from rfl]
      have hw : u+a-A≤u := by linarith
      have hr := Real.rpow_le_rpow_of_nonpos (show 0<u+a-A by linarith) hw (by norm_num : (-1/2:ℝ)≤0)
      exact mul_le_mul (centered_le hδ₀ hu') hr (Real.rpow_nonneg hu0 _) (by unfold g; positivity)
    · rw [hshift]
      apply le_trans _ integral_A_le
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith [hd1]) (by linarith)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun v hv => by
          unfold H; exact mul_nonneg (by unfold g; positivity) (Real.rpow_nonneg (sub_nonneg.mpr hv.1.le) _)))
        (hHI _ _)
  change (∫ u in (0:ℝ)..(1-δ), F u)≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFI 0 d) (hFI d (1-δ))]
  linarith
end GBLinnikSelbergMellinMoment0Shift
#print axioms GBLinnikSelbergMellinMoment0Shift.uniform_of_fixed
