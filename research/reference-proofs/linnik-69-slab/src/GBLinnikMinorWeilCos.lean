import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import GBLinnikWeilActualDecayCore

open MeasureTheory Set
namespace GBLinnikMinorWeilCos
open Real

/-- The angular transform of the unit-width compact cosine pulse, written
as twice the real half-interval integral. -/
noncomputable def pulseHat (r : ℝ) : ℝ :=
  2 * ∫ x in (0:ℝ)..(1/2:ℝ), cos (π*x) * cos (r*x)

private theorem product_to_sum (a b : ℝ) :
    2*cos a*cos b = cos (a-b)+cos (a+b) := by
  rw [cos_add,cos_sub]
  ring

private theorem int_cos_scaled (a : ℝ) (ha : a ≠ 0) (s t : ℝ) :
    (∫ x in s..t, cos (a*x)) = (sin (a*t)-sin (a*s))/a := by
  rw [intervalIntegral.integral_comp_mul_left cos ha, integral_cos, smul_eq_mul]
  ring

theorem pulseHat_formula (r : ℝ) (hr₁ : r ≠ π) (hr₂ : r ≠ -π) :
    pulseHat r = 2*π*cos (r/2)/(π^2-r^2) := by
  have h₁ : π-r ≠ 0 := sub_ne_zero.mpr hr₁.symm
  have h₂ : π+r ≠ 0 := by intro hh; exact hr₂ (by linarith)
  have h₃ : π^2-r^2 ≠ 0 := by rw [show π^2-r^2=(π-r)*(π+r) by ring]; exact mul_ne_zero h₁ h₂
  have hI (z : ℝ) :
      IntervalIntegrable (fun x : ℝ => cos (z*x)) volume 0 (1/2) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  unfold pulseHat
  rw [← intervalIntegral.integral_const_mul]
  have h (x : ℝ) : 2*(cos (π*x)*cos (r*x)) = cos ((π-r)*x)+cos ((π+r)*x) := by
    rw [sub_mul, add_mul, ← product_to_sum]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (hI (π-r)) (hI (π+r)),
    int_cos_scaled (π-r) h₁ _ _, int_cos_scaled (π+r) h₂ _ _]
  simp only [mul_zero,sin_zero,sub_zero]
  rw [show (π-r)*(1/2) = π/2-r/2 by ring, show (π+r)*(1/2)=r/2+π/2 by ring,
    sin_pi_div_two_sub, sin_add_pi_div_two]
  field_simp
  ring

theorem pulseHat_at_pi : pulseHat π = 1/2 := by
  unfold pulseHat
  rw [← intervalIntegral.integral_const_mul]
  have h (x : ℝ) : 2*(cos (π*x)*cos (π*x)) = 1+cos ((2*π)*x) := by
    rw [← mul_assoc,product_to_sum,sub_self,cos_zero,show (2*π)*x=π*x+π*x by ring]
  have hI : IntervalIntegrable (fun x : ℝ => cos ((2*π)*x)) volume 0 (1/2) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 (1/2) :=
    continuous_const.intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_add hI' hI, intervalIntegral.integral_const,
    int_cos_scaled (2*π) (by positivity) _ _,
    show (2*π)*(1/2)=π by ring]
  simp

theorem antitone_low : AntitoneOn pulseHat (Icc 0 (2*π)) := by
  intro r hr s hs hrs
  unfold pulseHat
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · intro x hx
    have hπ := pi_pos
    have h₁ : 0 ≤ π*x := mul_nonneg hπ.le hx.1
    have h₂ : π*x ≤ π/2 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hπ.le]
    have h₃ : s*x ≤ π := by
      have h := mul_le_mul hs.2 hx.2 hx.1 (by positivity : 0 ≤ 2*π)
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (antitoneOn_cos ⟨mul_nonneg hr.1 hx.1,(mul_le_mul_of_nonneg_right hrs hx.1).trans h₃⟩
        ⟨mul_nonneg hs.1 hx.1,h₃⟩ (mul_le_mul_of_nonneg_right hrs hx.1))
      (cos_nonneg_of_mem_Icc ⟨by linarith,h₂⟩)

attribute [local irreducible] Real.cos pulseHat

private theorem high_formula {r : ℝ} (hr : 2*π ≤ r) :
    pulseHat r = 2*π*cos (r/2-π)/(r^2-π^2) := by
  have hπ := pi_pos
  have h₁ : r ≠ π := by linarith
  have h₂ : r ≠ -π := by linarith
  rw [pulseHat_formula r h₁ h₂, cos_sub_pi, show π^2-r^2=-(r^2-π^2) by ring,
    div_neg, mul_neg, neg_div]

theorem antitone_high : AntitoneOn pulseHat (Icc (2*π) (3*π)) := by
  intro r hr s hs hrs
  have hπ := pi_pos
  have hR : r/2-π ∈ Icc 0 (π/2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hS : s/2-π ∈ Icc 0 (π/2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hD : 0 < r^2-π^2 := by
    rw [show r^2-π^2=(r-π)*(r+π) by ring]
    exact mul_pos (by linarith [hr.1]) (by linarith [hr.1])
  have hden : r^2-π^2 ≤ s^2-π^2 := by
    have hr₀ : 0 ≤ r := by linarith [hr.1]
    linarith only [pow_le_pow_left₀ hr₀ hrs 2]
  have hc : cos (s/2-π) ≤ cos (r/2-π) :=
    antitoneOn_cos ⟨hR.1,by linarith [hR.2]⟩ ⟨hS.1,by linarith [hS.2]⟩ (by linarith)
  have hn : 0 ≤ cos (s/2-π) := cos_nonneg_of_mem_Icc ⟨by linarith [hS.1],hS.2⟩
  calc
    pulseHat s = 2*π*cos (s/2-π)/(s^2-π^2) := high_formula hs.1
    _ ≤ 2*π*cos (r/2-π)/(r^2-π^2) :=
      div_le_div₀ (mul_nonneg (by positivity) (hn.trans hc)) (mul_le_mul_of_nonneg_left hc (by positivity)) hD hden
    _ = pulseHat r := (high_formula hr.1).symm

theorem antitone_first_lobe : AntitoneOn pulseHat (Icc 0 (3*π)) := by
  intro r hr s hs hrs
  have hp := pi_pos
  by_cases h : s ≤ 2*π
  · exact antitone_low ⟨hr.1,hrs.trans h⟩ ⟨hs.1,h⟩ hrs
  by_cases h' : 2*π ≤ r
  · exact antitone_high ⟨h',hr.2⟩ ⟨h'.trans hrs,hs.2⟩ hrs
  have ha : pulseHat (2*π) ≤ pulseHat r :=
    antitone_low ⟨hr.1,(le_of_not_ge h')⟩ ⟨by positivity,le_rfl⟩ (le_of_not_ge h')
  have hb : pulseHat s ≤ pulseHat (2*π) :=
    antitone_high ⟨le_rfl,by linarith⟩ ⟨le_of_not_ge h,hs.2⟩ (le_of_not_ge h)
  exact hb.trans ha

theorem first_lobe_nonneg {r : ℝ} (hr : r ∈ Icc 0 (3*π)) : 0 ≤ pulseHat r := by
  have hp := pi_pos
  have hh := antitone_first_lobe hr (show 3*π ∈ Icc (0:ℝ) (3*π) from ⟨by positivity,le_rfl⟩) hr.2
  have hz : pulseHat (3*π) = 0 := by
    rw [high_formula (show 2*π ≤ 3*π by linarith), show (3*π)/2-π=π/2 by ring,
      cos_pi_div_two]
    simp
  simpa only [hz] using hh

/-- The nonnegative autocorrelation Fourier multiplier on the first lobe.
Unit width; arbitrary width is obtained by the change of scale `r ↦ V*r`. -/
noncomputable def weilHat (r : ℝ) : ℝ := 2 * pulseHat r ^ 2

theorem weilHat_first_lobe : AntitoneOn weilHat (Icc 0 (3*π)) := by
  intro r hr s hs hrs
  unfold weilHat
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (first_lobe_nonneg hs)
    (antitone_first_lobe hr hs hrs) 2) (by norm_num)

theorem weilHat_at_pi : weilHat π = 1/2 := by
  unfold weilHat
  rw [pulseHat_at_pi]
  norm_num

/-- Angular multiplier rescaled to the script's positive width `V`. -/
noncomputable def weilHatWidth (V r : ℝ) : ℝ := V * weilHat (V*r)

theorem weilHatWidth_first_lobe (V : ℝ) (hV : 0 < V) :
    AntitoneOn (weilHatWidth V) (Icc 0 (3*π/V)) := by
  intro r hr s hs h
  unfold weilHatWidth
  apply mul_le_mul_of_nonneg_left _ hV.le
  apply weilHat_first_lobe
  · exact ⟨mul_nonneg hV.le hr.1, by
      have hh := (le_div_iff₀ hV).mp hr.2
      linarith only [show V*r=r*V from mul_comm ..,hh]⟩
  · exact ⟨mul_nonneg hV.le hs.1, by
      have hh := (le_div_iff₀ hV).mp hs.2
      linarith only [show V*s=s*V from mul_comm ..,hh]⟩
  · exact mul_le_mul_of_nonneg_left h hV.le

theorem weilHatWidth_formula (V r : ℝ) (h₁ : V*r ≠ π) (h₂ : V*r ≠ -π) :
    weilHatWidth V r = 8*π^2*V*cos (V*r/2)^2/(π^2-(V*r)^2)^2 := by
  unfold weilHatWidth weilHat
  rw [pulseHat_formula (V*r) h₁ h₂, div_pow]
  ring

theorem weilHatWidth_removable (V : ℝ) (hV : 0 < V) :
    weilHatWidth V (π/V) = V/2 := by
  unfold weilHatWidth
  rw [show V*(π/V)=π by field_simp, weilHat_at_pi]
  ring

#print axioms weilHatWidth_first_lobe
#print axioms weilHatWidth_formula
#print axioms weilHat_first_lobe
#print axioms pulseHat_formula
#print axioms pulseHat_at_pi
#print axioms antitone_low
end GBLinnikMinorWeilCos
