import GBLinnikMGlobShiftGeometry
import GBLinnikLaplaceTail

open MeasureTheory Set Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section
open scoped Classical

lemma centered_measurable (N : ℕ) (r : ℚ) :
    Measurable (fun θ => centeredPole N θ r) := by
  unfold centeredPole pole poleArg
  fun_prop

lemma global_core_measurable (N : ℕ) (r : ℚ) :
    MeasurableSet {θ | IsGlobal N θ r} := by
  by_cases h : (r.den:ℝ) ≤ Qglob N
  · simp only [IsGlobal,h,true_and]
    exact measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  · simp [IsGlobal,h]

theorem global_measurable {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    Measurable (globalPole N) := by
  intro T hT
  let s (r : ℚ) := {θ : ℝ | IsGlobal N θ r}
  let A := ⋃ r : ℚ, s r ∩ (fun θ => centeredPole N θ r) ⁻¹' T
  let B := if (0:ℂ) ∈ T then (⋃ r : ℚ, s r)ᶜ else (∅ : Set ℝ)
  have hA : MeasurableSet A := MeasurableSet.iUnion
    (fun r => (global_core_measurable N r).inter (centered_measurable N r hT))
  have hB : MeasurableSet B := by
    unfold B
    split
    · exact (MeasurableSet.iUnion fun r => global_core_measurable N r).compl
    · exact MeasurableSet.empty
  have he : (globalPole N) ⁻¹' T = A ∪ B := by
    ext θ
    have ha : θ ∈ A ↔ ∃ r, IsGlobal N θ r ∧ centeredPole N θ r ∈ T := by simp [A,s]
    have hb : θ ∈ B ↔ (0:ℂ)∈T ∧ ¬∃ r, IsGlobal N θ r := by
      unfold B
      split_ifs <;> simp_all [s]
    rw [mem_union,ha,hb]
    change globalPole N θ ∈ T ↔ _
    by_cases h : ∃ r, IsGlobal N θ r
    · obtain ⟨r,hr⟩ := h
      rw [globalPole_eq hN hr]
      constructor
      · exact fun hn => Or.inl ⟨r,hr,hn⟩
      · rintro (⟨w,hw,ht⟩ | ⟨_,hf⟩)
        · simpa only [global_unique hN hw hr] using ht
        · exact (hf ⟨r,hr⟩).elim
    · rw [globalPole_zero h]
      constructor
      · exact fun hn => Or.inr ⟨hn,h⟩
      · rintro (⟨r,hr,_⟩ | ⟨ht,_⟩)
        · exact (h ⟨r,hr⟩).elim
        · exact ht
  rw [he]
  exact hA.union hB

abbrev kern := GBLinnikLaplaceTail.kernel (6/5)

theorem global_shift_integrable {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ) :
    Integrable (fun v => kern v * globalPole N (shifted N θ v)) := by
  have hk := GBLinnikLaplaceTail.kernel_integrable (6/5) (by norm_num)
  have hm : Measurable (fun v => shifted N θ v) := by unfold shifted; fun_prop
  have hM := (global_measurable hN).comp hm
  apply (hk.norm.mul_const (Yof N)).mono' (hk.aestronglyMeasurable.mul hM.aestronglyMeasurable)
  filter_upwards with v
  change ‖kern v * globalPole N (shifted N θ v)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (global_abs_le_Y hN _) (norm_nonneg _)

theorem centered_shift_integrable {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ) (r : ℚ) :
    Integrable (fun v => kern v * centeredPole N (shifted N θ v) r) := by
  have hk := GBLinnikLaplaceTail.kernel_integrable (6/5) (by norm_num)
  have hm : Measurable (fun v => shifted N θ v) := by unfold shifted; fun_prop
  have hM := (centered_measurable N r).comp hm
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  apply (hk.norm.mul_const (Yof N)).mono' (hk.aestronglyMeasurable.mul hM.aestronglyMeasurable)
  filter_upwards with v
  change ‖kern v * centeredPole N (shifted N θ v) r‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pole_abs_le_Y (physical_positive hN).le _) (norm_nonneg _)

#print axioms global_measurable
#print axioms global_shift_integrable
#print axioms centered_shift_integrable
end
end GBLinnikMGlobPointwise
