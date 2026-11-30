import GBLinnikMinorWeilCos

open MeasureTheory Set
namespace GBLinnikMinorWeilCos
open Real

noncomputable def pulse : ℝ → ℝ :=
  (Icc (-(1/2:ℝ)) (1/2)).indicator (fun x => cos (π*x))

noncomputable def corr (t : ℝ) : ℝ := 2 * ∫ x : ℝ, pulse x * pulse (x+t)

theorem pulse_nonneg (x : ℝ) : 0 ≤ pulse x := by
  unfold pulse
  rw [indicator_apply]
  split_ifs with h
  · have hp := pi_pos
    exact cos_nonneg_of_mem_Icc
      ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 hp.le],
        by linarith only [mul_le_mul_of_nonneg_left h.2 hp.le]⟩
  · exact le_rfl

theorem corr_nonneg (t : ℝ) : 0 ≤ corr t := by
  unfold corr
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (pulse_nonneg _) (pulse_nonneg _))

theorem pulse_even (x : ℝ) : pulse (-x) = pulse x := by
  have h : -x ∈ Icc (-(1/2:ℝ)) (1/2) ↔ x ∈ Icc (-(1/2:ℝ)) (1/2) := by
    simp [mem_Icc]
    constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨by linarith,by linarith⟩
  unfold pulse
  by_cases hx : x ∈ Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx,mul_neg,cos_neg]
  · rw [indicator_of_notMem (fun h' => hx (h.mp h')),indicator_of_notMem hx]

theorem corr_even (t : ℝ) : corr (-t) = corr t := by
  unfold corr
  congr 1
  have hm : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp hm
    (fun x : ℝ => pulse x * pulse (x+(-t)))
  rw [← h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp
  rw [show -x + -t = -(x+t) by ring, pulse_even, pulse_even]

private theorem overlap (t : ℝ) (ht : 0 ≤ t) :
    (fun x => pulse x * pulse (x+t)) =
      (Icc (-(1/2:ℝ)) (1/2-t)).indicator (fun x => cos (π*x)*cos (π*(x+t))) := by
  funext x
  have h : x ∈ Icc (-(1/2:ℝ)) (1/2-t) ↔
      x ∈ Icc (-(1/2:ℝ)) (1/2) ∧ x+t ∈ Icc (-(1/2:ℝ)) (1/2) := by
    simp only [mem_Icc]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rintro ⟨⟨ha,_⟩,⟨_,hb⟩⟩
      exact ⟨ha,by linarith⟩
  unfold pulse
  by_cases h1 : x ∈ Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem h1]
    by_cases h2 : x+t ∈ Icc (-(1/2:ℝ)) (1/2)
    · rw [indicator_of_mem h2,indicator_of_mem (h.mpr ⟨h1,h2⟩)]
    · rw [indicator_of_notMem h2,indicator_of_notMem (fun h' => h2 (h.mp h').2),mul_zero]
  · rw [indicator_of_notMem h1,indicator_of_notMem (fun h' => h1 (h.mp h').1),zero_mul]

private theorem int_cos_affine (a b s t : ℝ) (ha : a ≠ 0) :
    (∫ x in s..t, cos (a*x+b)) = (sin (a*t+b)-sin (a*s+b))/a := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => sin (a*y+b)/a) (cos (a*x+b)) x := by
    intro x
    have h₁ := (hasDerivAt_id x).const_mul a |>.add_const b
    have h₂ := (hasDerivAt_sin (a*x+b)).comp x h₁ |>.div_const a
    convert h₂ using 1
    · rfl
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _)]
  ring

theorem corr_formula_nonneg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    corr t = (1-t)*cos (π*t)+sin (π*t)/π := by
  have hp := pi_pos
  have he : (-(1/2:ℝ)) ≤ 1/2-t := by linarith
  unfold corr
  rw [overlap t ht, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le he, ← intervalIntegral.integral_const_mul]
  have h (x : ℝ) : 2*(cos (π*x)*cos (π*(x+t))) = cos (π*t)+cos (2*π*x+π*t) := by
    have ha : π*x-π*(x+t) = -(π*t) := by ring
    have hb : π*x+π*(x+t) = 2*π*x+π*t := by ring
    rw [← mul_assoc, show 2*cos (π*x)*cos (π*(x+t)) = cos (π*x-π*(x+t))+cos (π*x+π*(x+t))
      by rw [cos_add,cos_sub]; ring, ha,hb,cos_neg]
  simp_rw [h]
  have hI : IntervalIntegrable (fun x : ℝ => cos (2*π*x+π*t)) volume (-(1/2)) (1/2-t) :=
    (continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun _ : ℝ => cos (π*t)) volume (-(1/2)) (1/2-t) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hI' hI, intervalIntegral.integral_const, smul_eq_mul,
    int_cos_affine (2*π) (π*t) _ _ (by positivity)]
  rw [show 2*π*(1/2-t)+π*t = π-π*t by ring,
    show 2*π*(-(1/2:ℝ))+π*t = π*t-π by ring]
  rw [sin_sub, sin_sub, sin_pi, cos_pi]
  ring

theorem corr_zero_of_one_lt (t : ℝ) (ht : 1 < t) : corr t = 0 := by
  unfold corr
  rw [overlap t (by linarith), Icc_eq_empty (by linarith : ¬ (-(1/2:ℝ)) ≤ 1/2-t)]
  simp

/-- Exact compact-support autocorrelation, including its boundary values. -/
theorem corr_formula (t : ℝ) :
    corr t = if |t| ≤ 1 then (1-|t|)*cos (π*|t|)+sin (π*|t|)/π else 0 := by
  have he : corr t = corr |t| := by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h,corr_even]
  rw [he]
  split_ifs with h
  · exact corr_formula_nonneg _ (abs_nonneg _) h
  · exact corr_zero_of_one_lt _ (lt_of_not_ge h)

#print axioms corr_formula
#print axioms corr_nonneg

end GBLinnikMinorWeilCos
