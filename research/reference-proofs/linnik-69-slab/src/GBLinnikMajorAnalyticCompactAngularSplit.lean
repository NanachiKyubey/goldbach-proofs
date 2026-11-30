import GBLinnikMajorAnalyticCompactNonPrincipal

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex

noncomputable section

def angularTail (N K d Q : ℕ) : ℝ :=
  ∑ j : Fin ((Q+1)/2), if 1<2*j.val+1 then denominatorMass N K d (2*j.val+1) else 0

lemma cores_exact {Q : ℕ} (hQ : 1≤Q) :
    (indices Q).filter (fun i => ¬1 < i.1.1) = indices 1 := by
  ext i
  simp only [mem_filter,mem_indices]
  constructor
  · rintro ⟨⟨_,ho,ha,hc⟩,h⟩
    exact ⟨by omega,ho,ha,hc⟩
  · rintro ⟨h,ho,ha,hc⟩
    exact ⟨⟨h.trans hQ,ho,ha,hc⟩,by omega⟩

theorem full_nonprincipal_difference {N K d Q : ℕ} (hQ : 1≤Q) :
    completeModel N Q (circleWeight N K d)-completeModel N 1 (circleWeight N K d) =
      ∑ i ∈ (indices Q).filter (fun i => 1 < i.1.1),
        ∫ β in -(1/2:ℝ)..1/2, modelIntegrand N (circleWeight N K d) i β := by
  unfold completeModel
  rw [←cores_exact hQ]
  have h := (Finset.sum_filter_add_sum_filter_not (indices Q) (fun i => 1 < i.1.1)
    (fun i => ∫ β in -(1/2:ℝ)..1/2, modelIntegrand N (circleWeight N K d) i β)).symm
  nth_rw 1 [h]
  exact add_sub_cancel_right _ _

/-- The principal completed model lowered by precisely the nonprincipal
angular budget, with both q=1 twins excluded from that budget. -/
theorem completed_major_lower {N K d Q : ℕ} (hN : 0<N) (hQ : 1≤Q) :
    (completeModel N 1 (circleWeight N K d)).re/((3/4:ℝ)*N)-angularTail N K d Q ≤
      (completeModel N Q (circleWeight N K d)).re/((3/4:ℝ)*N) := by
  have h := (angular_nonprincipal_contraction N K d Q)
  change _ ≤ ((3/4:ℝ)*N)*angularTail N K d Q at h
  have hb := (norm_sum_le _ _).trans h
  rw [←full_nonprincipal_difference hQ] at hb
  have hR := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.sub_re] at hR
  have hn : 0<(3/4:ℝ)*N := by positivity
  let S : ℝ := ((3/4:ℝ)*N)
  have he (a b : ℝ) : a/S-b=(a-S*b)/S := by
    unfold S
    field_simp [hn.ne']
  change _/S-_≤_/S
  rw [he]
  exact (div_le_div_iff_of_pos_right hn).2 (by unfold S; linarith only [hR])

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.completed_major_lower
