import GBLinnikMajorAnalyticLogRadius
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
namespace GBLinnikMajorAnalyticWindow

private theorem holder_two : (2:ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]
  norm_num

noncomputable def l2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

theorem holder_l2_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤ l2 μ f * l2 μ g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg holder_two (ae_of_all μ hf₀) (ae_of_all μ hg₀)
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using hg : MemLp g (ENNReal.ofReal 2) μ)
  simpa only [l2, Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- Sharp integral Minkowski in real L² for the nonnegative norm of a measurable
window packet. Product integrability is explicit, so there is no scalar interchange hypothesis. -/
theorem minkowski_l2_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (F : X → Y → ℝ) (hpos : ∀ x y, 0 ≤ F x y)
    (hF : ∀ y, MemLp (fun x => F x y) 2 μ)
    (hH : MemLp (fun x => ∫ y, F x y ∂ν) 2 μ)
    (hprod : Integrable (fun p : X × Y => (∫ v, F p.1 v ∂ν) * F p.1 p.2) (μ.prod ν))
    (hR : Integrable (fun y => l2 μ (fun x => F x y)) ν) :
    l2 μ (fun x => ∫ y, F x y ∂ν) ≤ ∫ y, l2 μ (fun x => F x y) ∂ν := by
  let H (x : X) := ∫ y, F x y ∂ν
  have hH₀ (x : X) : 0 ≤ H x := integral_nonneg (hpos x)
  have hI₀ : 0 ≤ ∫ x, H x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hR₀ : 0 ≤ ∫ y, l2 μ (fun x => F x y) ∂ν :=
    integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have hEq : (∫ x, H x ^ 2 ∂μ) = ∫ y, ∫ x, H x * F x y ∂μ ∂ν := by
    have h := integral_integral_swap (f := fun x y => H x * F x y) hprod
    simp_rw [integral_const_mul] at h
    change (∫ x, H x * H x ∂μ) = ∫ y, ∫ x, H x * F x y ∂μ ∂ν at h
    simpa only [← pow_two] using h
  have hB : (∫ x, H x ^ 2 ∂μ) ≤ l2 μ H * ∫ y, l2 μ (fun x => F x y) ∂ν := by
    rw [hEq,← integral_const_mul]
    have hh' := hprod.swap.integral_prod_left
    apply integral_mono hh' (hR.const_mul _)
    exact fun y => holder_l2_nonneg hH₀ (fun x => hpos x y) hH (hF y)
  change l2 μ H ≤ _
  have hSq : (l2 μ H)^2 = ∫ x, H x ^ 2 ∂μ := Real.sq_sqrt hI₀
  by_cases hzero : l2 μ H = 0
  · rw [hzero]; exact hR₀
  · have hp : 0 < l2 μ H := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    rw [← hSq, pow_two] at hB
    exact le_of_mul_le_mul_left hB hp

theorem l2_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 μ (fun x => f x+g x) ≤ l2 μ f+l2 μ g := by
  have hcross : Integrable (fun x => f x * g x) μ := by
    exact hf.integrable_mul hg
  have hc := holder_l2_nonneg hf₀ hg₀ hf hg
  unfold l2 at *
  have hEq : (∫ x, (f x+g x)^2 ∂μ) =
      (∫ x, f x^2 ∂μ)+2*(∫ x, f x*g x ∂μ)+(∫ x, g x^2 ∂μ) := by
    simp_rw [show ∀ x, (f x+g x)^2=f x^2+2*(f x*g x)+g x^2 from fun _ => by ring]
    calc
      _ = (∫ x, f x^2+2*(f x*g x) ∂μ) + ∫ x, g x^2 ∂μ :=
        integral_add (hf.integrable_sq.add (hcross.const_mul 2)) hg.integrable_sq
      _ = _ := by
        have h := integral_add hf.integrable_sq (hcross.const_mul 2)
        change (∫ x, f x^2 + 2 * (f x*g x) ∂μ) =
          (∫ x, f x^2 ∂μ) + ∫ x, 2 * (f x*g x) ∂μ at h
        rw [h,integral_const_mul]
  have h1 : 0 ≤ ∫ x, f x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x, g x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [hEq]
  nlinarith only [hc,Real.sq_sqrt h1,Real.sq_sqrt h2]

/-- Window packet inequality: dominance by a frozen packet plus the integrated
variation packet loses no extra triangle-inequality constant. -/
theorem l2_window_packet {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (f g : X → ℝ) (F : X → Y → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hF₀ : ∀ x y, 0 ≤ F x y)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : ∀ y, MemLp (fun x => F x y) 2 μ)
    (hH : MemLp (fun x => ∫ y, F x y ∂ν) 2 μ)
    (hprod : Integrable (fun p : X × Y => (∫ v, F p.1 v ∂ν) * F p.1 p.2) (μ.prod ν))
    (hR : Integrable (fun y => l2 μ (fun x => F x y)) ν)
    (hDom : ∀ᵐ x ∂μ, f x ≤ g x + ∫ y, F x y ∂ν) :
    l2 μ f ≤ l2 μ g + ∫ y, l2 μ (fun x => F x y) ∂ν := by
  let H : X → ℝ := fun x => ∫ y, F x y ∂ν
  have hH₀ (x : X) : 0 ≤ H x := integral_nonneg (hF₀ x)
  calc
    _ ≤ l2 μ (fun x => g x + H x) := by
      apply Real.sqrt_le_sqrt
      refine integral_mono_ae hf.integrable_sq (hg.add hH).integrable_sq ?_
      filter_upwards [hDom] with x hx
      exact pow_le_pow_left₀ (hf₀ x) hx 2
    _ ≤ l2 μ g + l2 μ H := l2_add_le hg₀ hH₀ hg hH
    _ ≤ _ := add_le_add_right (minkowski_l2_nonneg F hF₀ hF hH hprod hR) _

end GBLinnikMajorAnalyticWindow

#print axioms GBLinnikMajorAnalyticWindow.minkowski_l2_nonneg

#print axioms GBLinnikMajorAnalyticWindow.l2_window_packet
