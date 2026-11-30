import GBLinnikWeilSmallShift

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallPadMoments
open GBLinnikWeilSmallShift

lemma translation (S : ℝ) : MeasurePreserving (fun t : ℝ => t-S) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-S)

lemma translation_emb (S : ℝ) : MeasurableEmbedding (fun t : ℝ => t-S) := by
  rw [show (fun t : ℝ => t-S) = (⇑(Homeomorph.addRight (-S))) by
    funext t
    simp [sub_eq_add_neg]]
  exact (Homeomorph.addRight (-S)).isClosedEmbedding.measurableEmbedding

lemma translation_Ioi (S : ℝ) : (fun t : ℝ => t-S) ⁻¹' Ioi 0 = Ioi S := by
  ext t
  simp only [mem_preimage,mem_Ioi,sub_pos]

lemma moment_pair (F : ℝ → ℝ) (hC : Continuous F)
    (h0 : IntegrableOn F (Ioi 0)) (h1 : IntegrableOn (fun t => t*F t) (Ioi 0))
    {S : ℝ} (hS : 0≤S) :
    IntegrableOn (pad F S) (Ioi 0) ∧
    IntegrableOn (fun t => t*pad F S t) (Ioi 0) ∧
    (∫ t in Ioi 0, pad F S t) = (∫ t in Ioi 0,F t)+S*F 0 ∧
    (∫ t in Ioi 0, t*pad F S t) =
      (∫ t in Ioi 0,t*F t)+S*(∫ t in Ioi 0,F t)+S^2/2*F 0 := by
  have hpad : Continuous (pad F S) := by unfold pad; fun_prop
  have hL0 : IntegrableOn (pad F S) (Ioc 0 S) :=
    hpad.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hL1 : IntegrableOn (fun t => t*pad F S t) (Ioc 0 S) :=
    (continuous_id.mul hpad).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he0 (t : ℝ) (ht : t∈Ioc 0 S) : pad F S t=F 0 := by
    unfold pad
    rw [abs_of_nonneg ht.1.le,max_eq_left (sub_nonpos.mpr ht.2)]
  have he1 (t : ℝ) (ht : t∈Ioi S) : pad F S t=F (t-S) := by
    unfold pad
    rw [abs_of_nonneg (hS.trans ht.le),max_eq_right (sub_nonneg.mpr ht.le)]
  have hR0 : IntegrableOn (pad F S) (Ioi S) := by
    have h := ((translation S).integrableOn_comp_preimage (translation_emb S)).2 h0
    rw [translation_Ioi] at h
    exact IntegrableOn.congr_fun h (fun t ht => (he1 t ht).symm) measurableSet_Ioi
  let T (t : ℝ) := (t+S)*F t
  have hT : IntegrableOn T (Ioi 0) := by
    have h := h1.add (h0.const_mul S)
    convert h using 1
    ext t
    change (t+S)*F t=t*F t+S*F t
    ring
  have hRT (t : ℝ) (ht : t∈Ioi S) : T (t-S)=t*pad F S t := by
    unfold T
    rw [sub_add_cancel,he1 t ht]
  have hR1 : IntegrableOn (fun t => t*pad F S t) (Ioi S) := by
    have h := ((translation S).integrableOn_comp_preimage (translation_emb S)).2 hT
    rw [translation_Ioi] at h
    exact IntegrableOn.congr_fun h hRT measurableSet_Ioi
  have hU := Ioc_union_Ioi_eq_Ioi hS
  have hD : Disjoint (Ioc 0 S) (Ioi S) := Ioc_disjoint_Ioi le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hU,integrableOn_union]; exact ⟨hL0,hR0⟩
  · rw [←hU,integrableOn_union]; exact ⟨hL1,hR1⟩
  · have hEq := (translation S).setIntegral_preimage_emb (translation_emb S) F (Ioi 0)
    rw [translation_Ioi] at hEq
    have hTail : (∫ t in Ioi S, pad F S t) = ∫ t in Ioi 0,F t :=
      (setIntegral_congr_fun measurableSet_Ioi he1).trans hEq
    have hHead : (∫ t in Ioc 0 S, pad F S t) = S*F 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc he0,←intervalIntegral.integral_of_le hS,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    rw [←hU,setIntegral_union hD measurableSet_Ioi hL0 hR0,hTail,hHead,hU,add_comm]
  · have hEq := (translation S).setIntegral_preimage_emb (translation_emb S) T (Ioi 0)
    rw [translation_Ioi] at hEq
    have hTail : (∫ t in Ioi S, t*pad F S t) = ∫ t in Ioi 0,T t :=
      (setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hRT t ht).symm)).trans hEq
    have hHead : (∫ t in Ioc 0 S, t*pad F S t) = S^2/2*F 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [he0 t ht]),
        ←intervalIntegral.integral_of_le hS,intervalIntegral.integral_mul_const,integral_id]
      ring
    rw [←hU,setIntegral_union hD measurableSet_Ioi hL1 hR1,hTail,hHead]
    have ht : (∫ t in Ioi 0, T t)=(∫ t in Ioi 0,t*F t)+S*(∫ t in Ioi 0,F t) := by
      unfold T
      simp_rw [add_mul]
      rw [integral_add h1 (h0.const_mul S),integral_const_mul]
    rw [ht,hU]
    ring

#print axioms moment_pair
end GBLinnikSmallPadMoments
