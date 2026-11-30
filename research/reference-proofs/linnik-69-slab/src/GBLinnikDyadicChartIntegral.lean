import GBLinnikDyadicArcGeometry

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicChartIntegral

/-- Full signed chart charge upper-bounds any part of its real translate.
Inclusion, not disjointness between different charts, is enough. -/
theorem shift_mask_charge (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0≤f x)
    {l r c : ℝ} (hlr : l≤r) {E : Set ℝ} (hE : MeasurableSet E) :
    Integrable (Icc (l+c) (r+c) |>.indicator (fun x => f (x-c))) (volume.restrict E) ∧
    (∫ x in E, (Icc (l+c) (r+c)).indicator (fun x => f (x-c)) x) ≤ ∫ β in l..r, f β := by
  let g (x : ℝ) := f (x-c)
  let A := Icc (l+c) (r+c)
  have hg : Continuous g := hf.comp (continuous_id.sub continuous_const)
  have hi : IntegrableOn g A := hg.integrableOn_Icc
  have hI : Integrable (A.indicator g) volume := hi.integrable_indicator measurableSet_Icc
  refine ⟨hI.mono_measure Measure.restrict_le_self,?_⟩
  have hle : (∫ x in E, A.indicator g x) ≤ ∫ x, A.indicator g x :=
    setIntegral_le_integral hI (Filter.Eventually.of_forall (fun x => indicator_nonneg (fun y _ => hf₀ (y-c)) x))
  apply hle.trans_eq
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show l+c≤r+c by linarith)]
  have ht := intervalIntegral.integral_comp_sub_right f (a := l+c) (b := r+c) c
  simpa [g] using ht

/-- Two boundary pieces of the q=1 chart use opposite halves of the same
signed interval. No duplicate full-window charge. -/
theorem wrap_mask_charge (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0≤f x)
    {d : ℝ} (hd : 0≤d) {E : Set ℝ} (hE : MeasurableSet E) :
    let gp := (Icc 0 d).indicator f
    let gm := (Icc (1-d) 1).indicator (fun x => f (x-1))
    Integrable (fun x => gp x+gm x) (volume.restrict E) ∧
    (∫ x in E, gp x+gm x) ≤ ∫ β in -d..d, f β := by
  intro gp gm
  have hP := shift_mask_charge f hf hf₀ (l:=0) (r:=d) (c:=0) hd hE
  simp only [add_zero,sub_zero] at hP
  have hM := shift_mask_charge f hf hf₀ (l:=-d) (r:=0) (c:=1)
    (by linarith) hE
  rw [zero_add,show -d+1=1-d by ring] at hM
  refine ⟨hP.1.add hM.1,?_⟩
  rw [integral_add hP.1 hM.1]
  exact (add_le_add hP.2 hM.2).trans_eq (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))

#print axioms shift_mask_charge
#print axioms wrap_mask_charge
end GBLinnikDyadicChartIntegral

namespace GBLinnikDyadicChartIntegral
open GBLinnikDyadicVertical (width)

def chart (k : ℕ) (c d : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℝ :=
  if k=0 then
    (Icc 0 d).indicator (fun x => ‖F x‖) x +
    (Icc (1-d) 1).indicator (fun x => ‖F (x-1)‖) x
  else (Icc (-width k d+c) (width k d+c)).indicator (fun x => ‖F (x-c)‖) x

theorem chart_nonneg (k : ℕ) (c d : ℝ) (F : ℝ → ℂ) (x : ℝ) :
    0≤chart k c d F x := by
  unfold chart
  split
  · exact add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · exact indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem chart_sq (k : ℕ) (c d : ℝ) (F : ℝ → ℂ) (hF : Continuous F)
    (hd : 0≤d) (hd' : d<1/2) {E : Set ℝ} (hE : MeasurableSet E) :
    Integrable (fun x => (chart k c d F x)^2) (volume.restrict E) ∧
    (∫ x in E, (chart k c d F x)^2)≤ ∫ β in -width k d..width k d, ‖F β‖^2 := by
  by_cases hk : k=0
  · subst k
    have he (x : ℝ) : (chart 0 c d F x)^2 =
        (Icc 0 d).indicator (fun x => ‖F x‖^2) x +
        (Icc (1-d) 1).indicator (fun x => ‖F (x-1)‖^2) x := by
      unfold chart
      rw [if_pos rfl]
      by_cases h0 : x∈Icc (0:ℝ) d
      · have h1 : x∉Icc (1-d) 1 := by intro h; linarith [h0.2,h.1]
        simp [h0,h1]
      · by_cases h1 : x∈Icc (1-d) 1 <;> simp [h0,h1]
    simp_rw [he]
    simpa only [width,pow_zero,one_mul] using
      wrap_mask_charge (fun x => ‖F x‖^2) (hF.norm.pow 2) (fun x => sq_nonneg _) hd hE
  · have he (x : ℝ) : (chart k c d F x)^2 =
        (Icc (-width k d+c) (width k d+c)).indicator (fun x => ‖F (x-c)‖^2) x := by
      unfold chart
      simp only [ite_eq_right hk]
      by_cases h : x∈Icc (-width k d+c) (width k d+c) <;> simp [h]
    simp_rw [he]
    have hwd : 0≤width k d := by unfold width; positivity
    exact shift_mask_charge (fun x => ‖F x‖^2) (hF.norm.pow 2) (fun _ => sq_nonneg _)
      (l:=-width k d) (r:=width k d) (c:=c) (by linarith) hE

#print axioms chart_sq
end GBLinnikDyadicChartIntegral
