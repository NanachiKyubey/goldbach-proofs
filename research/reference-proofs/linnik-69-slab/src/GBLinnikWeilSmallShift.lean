import GBLinnikWeilActualVarianceJensen

open MeasureTheory Set Finset
namespace GBLinnikWeilSmallShift
noncomputable section

def pad (H : ℝ → ℝ) (S t : ℝ) : ℝ := H (max 0 (|t|-S))

theorem pad_continuous {H : ℝ → ℝ} (hH : Continuous H) (S : ℝ) : Continuous (pad H S) := by
  unfold pad
  fun_prop

theorem pad_nonneg {H : ℝ → ℝ} (hH : ∀ t ≥ 0, 0 ≤ H t) (S t : ℝ) : 0 ≤ pad H S t :=
  hH _ (le_max_left ..)

theorem pad_le_zero {H : ℝ → ℝ} (hH : AntitoneOn H (Set.Ici 0)) (S t : ℝ) :
    pad H S t ≤ H 0 := hH (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_left ..)) (le_max_left ..)

theorem shift_le (γ s S : ℝ) (hs : s ∈ Set.Icc (-S) S) :
    max 0 (|γ-s|-S) ≤ |γ| := by
  apply max_le (abs_nonneg _)
  have h := abs_sub γ s
  linarith only [h,abs_le.mpr hs]

private theorem inner_integrable (ρ H : ℝ → ℝ) (S γ : ℝ)
    (hρ : Continuous ρ) (hρi : Integrable ρ) (hρ₀ : ∀ t, 0 ≤ ρ t)
    (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0)) (hH₀ : ∀ t ≥ 0, 0 ≤ H t) :
    Integrable (fun s => ρ s * pad H S (γ-s)) := by
  refine (hρi.mul_const (H 0)).mono'
    (hρ.mul ((pad_continuous hHc S).comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (hρ₀ s) (pad_nonneg hH₀ S _))]
  exact mul_le_mul_of_nonneg_left (pad_le_zero hH S _) (hρ₀ s)

/-- The shift trick: a positive mass in [-S,S] captures the unshifted
monotone value at every ordinate, with no assumption on signs of ordinates. -/
theorem shift_lower (ρ H : ℝ → ℝ) (S γ m : ℝ)
    (hρ : Continuous ρ) (hρi : Integrable ρ) (hρ₀ : ∀ t, 0 ≤ ρ t)
    (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0)) (hH₀ : ∀ t ≥ 0, 0 ≤ H t)
    (hm : m ≤ ∫ s in Set.Icc (-S) S, ρ s) :
    m*H |γ| ≤ ∫ s, ρ s * pad H S (γ-s) := by
  have hi := inner_integrable ρ H S γ hρ hρi hρ₀ hHc hH hH₀
  have hHγ := hH₀ (|γ|) (abs_nonneg _)
  calc
    _ ≤ (∫ s in Set.Icc (-S) S, ρ s)*H |γ| := mul_le_mul_of_nonneg_right hm hHγ
    _ = ∫ s in Set.Icc (-S) S, ρ s * H |γ| := by rw [integral_mul_const]
    _ ≤ ∫ s in Set.Icc (-S) S, ρ s * pad H S (γ-s) := by
      apply setIntegral_mono_on (hρi.mul_const _).integrableOn hi.integrableOn measurableSet_Icc
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (hρ₀ s)
      exact hH (Set.mem_Ici.mpr (le_max_left ..)) (Set.mem_Ici.mpr (abs_nonneg _)) (shift_le γ s S hs)
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun s => mul_nonneg (hρ₀ s) (pad_nonneg hH₀ S _))) hi

/-- Transfer a finite collection of zero terms through a positive kernel. The
row bound and scalar weighted integrability are the only external inputs. -/
theorem finite_transfer {ι : Type*} (Z : Finset ι) (γ w : ι → ℝ)
    (ρ H R : ℝ → ℝ) (S m : ℝ)
    (hρ : Continuous ρ) (hρi : Integrable ρ) (hρ₀ : ∀ t, 0 ≤ ρ t)
    (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0)) (hH₀ : ∀ t ≥ 0, 0 ≤ H t)
    (hw : ∀ i ∈ Z, 0 ≤ w i) (hm : m ≤ ∫ s in Set.Icc (-S) S, ρ s)
    (hR : ∀ t, (∑ i ∈ Z, w i*ρ (γ i-t)) ≤ R t)
    (hiR : Integrable (fun t => pad H S t*R t)) :
    m*(∑ i ∈ Z, w i*H |γ i|) ≤ ∫ t, pad H S t*R t := by
  let F (i : ι) (t : ℝ) := w i*(ρ (γ i-t)*pad H S t)
  have hk (i : ι) : Integrable (fun t => ρ (γ i-t)*pad H S t) := by
    have hi := (inner_integrable ρ H S (γ i) hρ hρi hρ₀ hHc hH hH₀).comp_sub_left (γ i)
    convert hi using 1
    ext t
    rw [show γ i-(γ i-t)=t by ring]
  have hi (i : ι) (_ : i ∈ Z) : Integrable (F i) := (hk i).const_mul _
  calc
    _ = ∑ i ∈ Z, w i*(m*H |γ i|) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ∑ i ∈ Z, ∫ t, F i t := by
      apply sum_le_sum
      intro i hiZ
      have hh := shift_lower ρ H S (γ i) m hρ hρi hρ₀ hHc hH hH₀ hm
      unfold F
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hw i hiZ)
      refine hh.trans_eq ?_
      rw [← integral_sub_left_eq_self (μ := volume) (fun s => ρ s * pad H S (γ i-s)) (γ i)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by dsimp; rw [show γ i-(γ i-t)=t by ring])
    _ = ∫ t, ∑ i ∈ Z, F i t := (integral_finsetSum _ hi).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ hi) hiR
      intro t
      have hh : (∑ i ∈ Z, F i t) = pad H S t*(∑ i ∈ Z, w i*ρ (γ i-t)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        unfold F
        ring
      change (∑ i ∈ Z, F i t) ≤ pad H S t*R t
      rw [hh]
      exact mul_le_mul_of_nonneg_left (hR t) (pad_nonneg hH₀ S t)

theorem infinite_transfer {ι : Type*} (γ w : ι → ℝ)
    (ρ H R : ℝ → ℝ) (S m : ℝ) (hm₀ : 0 < m)
    (hρ : Continuous ρ) (hρi : Integrable ρ) (hρ₀ : ∀ t, 0 ≤ ρ t)
    (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0)) (hH₀ : ∀ t ≥ 0, 0 ≤ H t)
    (hw : ∀ i, 0 ≤ w i) (hm : m ≤ ∫ s in Set.Icc (-S) S, ρ s)
    (hR : ∀ Z : Finset ι, ∀ t, (∑ i ∈ Z, w i*ρ (γ i-t)) ≤ R t)
    (hiR : Integrable (fun t => pad H S t*R t)) :
    Summable (fun i => w i*H |γ i|) ∧
      m*(∑' i, w i*H |γ i|) ≤ ∫ t, pad H S t*R t := by
  have h (Z : Finset ι) :
      (∑ i ∈ Z, w i*H |γ i|) ≤ (∫ t, pad H S t*R t)/m :=
    (le_div_iff₀ hm₀).2 (by
      simpa only [mul_comm] using finite_transfer Z γ w ρ H R S m hρ hρi hρ₀
        hHc hH hH₀ (fun i _ => hw i) hm (hR Z) hiR)
  have hs := summable_of_sum_le (f := fun i => w i*H |γ i|)
    (fun i => mul_nonneg (hw i) (hH₀ _ (abs_nonneg _))) h
  refine ⟨hs,?_⟩
  simpa only [mul_comm] using (le_div_iff₀ hm₀).1 (hs.tsum_le_of_sum_le h)

#print axioms infinite_transfer
#print axioms shift_lower
#print axioms finite_transfer

end
end GBLinnikWeilSmallShift
