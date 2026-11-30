import GBLinnikMajorAnalyticCompactAngularSplit
import GBLinnikOuterActual

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex GBLinnikSlabs GBLinnikOuterActual
open GBLinnikOddCirclePeriod (weight)

noncomputable section
set_option maxHeartbeats 1000000

lemma outer_union_filtered {q : ℕ} (hq : 1≤q) {L : ℝ} (hL : 0≤L)
    (hS : 8*L*(q:ℝ)^2<1) :
    major q L \ major 1 L = ⋃ i ∈ (indices q).filter (fun i => 1 < i.1.1),arc L i := by
  ext x
  constructor
  · intro hx
    obtain ⟨hB,hA⟩ := hx
    simp only [major,mem_iUnion] at hB
    obtain ⟨i,hi,hx⟩ := hB
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,hx⟩⟩
    by_contra! h
    apply hA
    have h' : i ∈ indices 1 := by
      have hi' := mem_indices.mp hi
      exact mem_indices.mpr ⟨h,hi'.2⟩
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h',hx⟩⟩
  · intro hx
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hx⟩ := hx
    obtain ⟨hi,hQ⟩ := mem_filter.mp hi
    refine ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩,?_⟩
    intro ha
    simp only [major,mem_iUnion] at ha
    obtain ⟨j,hj,hxj⟩ := ha
    have hj' := mem_indices.mp hj
    have hJ : j ∈ indices q := mem_indices.mpr ⟨hj'.1.trans hq,hj'.2⟩
    have hij : i≠j := by intro he; rw [he] at hQ; omega
    exact (Set.disjoint_left.mp (arcs_disjoint hL hS hi hJ hij)) hx hxj

lemma angular_full_atom_integral {N K d : ℕ} (hN : 0<N) (i : (ℕ × ℕ) × Bool) :
    (∫ β in -(1/2:ℝ)..1/2, ‖modelIntegrand N (circleWeight N K d) i β‖) =
      ((3:ℝ)*N/8)*(‖GBLinnikMajorAnalyticCompactDiscrete.moebiusRatio i.1.1‖^2*angularMean N K d i.1.1 i.1.2) := by
  simp_rw [angular_twin]
  rw [intervalIntegral.integral_const_mul]
  unfold angularMean
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp

theorem outsideCharge_bound {N d q : ℕ} (hN : 0<N) (hq : 1≤q) {L : ℝ}
    (hL : 0≤L) (hL2 : L≤1/2) (hS : 8*L*(q:ℝ)^2<1) :
    outsideCharge N d q L (major q L) (major 1 L) ≤
      ((3/4:ℝ)*N)*angularTail N (slab N) d q := by
  let B : Finset ((ℕ × ℕ) × Bool) := (indices q).filter fun i => 1 < i.1.1
  let F : ℝ→ℝ := fun t => ‖weight N d t‖*‖model N q L t‖^2
  let G : ((ℕ × ℕ) × Bool)→ℝ→ℝ := fun i β =>
    ‖modelIntegrand N (circleWeight N (slab N) d) i β‖
  have hI := norm_model_integrable (N:=N) hL hS _ (weight_cont N d)
  have hB : (↑B : Set ((ℕ × ℕ) × Bool)).Pairwise (fun i j => Disjoint (arc L i) (arc L j)) :=
    fun i hi j hj hi' => arcs_disjoint hL hS (mem_filter.mp hi).1 (mem_filter.mp hj).1 hi'
  have hPull : (∫ x in ⋃ i ∈ B, arc L i,F x) =
      ∑ i ∈ B,∫ β in -L..L, G i β := by
    apply GBLinnikMajorAnalyticCompactGeometry.major_arc_union_integral _ (fun i => (center i:ℝ)) hL hB
    · intro i hi
      apply hI.mono_set
      intro x hx
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨(mem_filter.mp hi).1,hx⟩⟩
    · intro i hi β hβ
      have hx : (center i:ℝ)+β∈arc L i := by
        change (center i:ℝ)-L < (center i:ℝ)+β ∧ (center i:ℝ)+β≤(center i:ℝ)+L
        exact ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
      unfold F G modelIntegrand
      rw [model_of_mem_arc hL hS (mem_filter.mp hi).1 hx,
        show (center i:ℝ)+β-(center i:ℝ)=β by ring,norm_mul,norm_pow]
      rfl
  have hComp (i : (ℕ × ℕ) × Bool) : Continuous (G i) := by
    unfold G modelIntegrand
    have hW := circleWeight_continuous N (slab N) d
    exact (((hW.comp (continuous_const.add continuous_id)).mul ((atom_continuous N i).pow 2))).norm
  have hExt (i : (ℕ × ℕ) × Bool) :
      (∫ β in -L..L,G i β) ≤ ∫ β in -(1/2:ℝ)..1/2,G i β := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by norm_num)]
    have hInt := (hComp i).integrableOn_Icc (μ:=volume) (a:=-(1/2:ℝ)) (b:=1/2)
    refine setIntegral_mono_set (hInt.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (Filter.Eventually.of_forall ?_)
    exact Ioc_subset_Ioc (by linarith) hL2
  unfold outsideCharge
  rw [outer_union_filtered hq hL hS]
  change (∫ x in ⋃ i ∈ B,arc L i,F x)≤_
  rw [hPull]
  refine (sum_le_sum fun i _ => hExt i).trans_eq ?_
  unfold G B angularTail
  simp_rw [angular_full_atom_integral hN]
  rw [Finset.sum_filter,regroup q (fun k a => if 1 < k then
    ((3:ℝ)*N/8)*(‖GBLinnikMajorAnalyticCompactDiscrete.moebiusRatio k‖^2*angularMean N (slab N) d k a) else 0)]
  have he (k : ℕ) :
    (∑ a ∈ reduced k, if 1 < k then ((3:ℝ)*N/8)*(‖GBLinnikMajorAnalyticCompactDiscrete.moebiusRatio k‖^2*
      angularMean N (slab N) d k a.val) else 0) =
        ((3:ℝ)*N/8)*(if 1 < k then denominatorMass N (slab N) d k else 0) := by
    by_cases h : 1 < k
    · unfold denominatorMass
      simp only [if_pos h,← Finset.mul_sum]
    · simp [h]
  simp_rw [he,←Finset.mul_sum]
  ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.outsideCharge_bound
