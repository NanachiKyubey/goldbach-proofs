import GBLinnikMajorAnalyticCompactRemainingLag
import GBLinnikMajorAnalyticCompactAngularOutside

open Finset Nat LinnikMajorIndex
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhiCumulative
noncomputable section

def exceptionalAngular (N K d B : ℕ) : ℝ :=
  ∑ q ∈ (sqOdds B).filter (fun q => 1<q),denominatorMass N K d q

theorem angularTail_split {N K d B Q : ℕ} (hB0 : 1≤B) (hB : B≤Q) :
    angularTail N K d Q=exceptionalAngular N K d B+remainingAngular N K d B Q := by
  let f : ℕ→ℝ := denominatorMass N K d
  have hO : ((range (Q+1)).filter Odd)=odds Q := by
    ext q
    simp only [mem_filter,mem_range,odds_mem,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.2.pos,h.1,h.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩
  unfold angularTail exceptionalAngular remainingAngular
  change (∑ j : Fin ((Q+1)/2), if 1<2*j.val+1 then f (2*j.val+1) else 0)=_
  rw [sum_odd_range (f:=fun q=>if 1<q then f q else 0),hO,←Finset.sum_filter]
  have hS : (((sqOdds Q).filter (fun q => 1<q))) ⊆ (odds Q).filter (fun q => 1<q) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  have he : (∑ q ∈ (sqOdds Q).filter (fun q => 1<q),f q)=
      ∑ q ∈ (odds Q).filter (fun q => 1<q),f q := by
    apply Finset.sum_subset hS
    intro q hq hn
    have hSq : ¬Squarefree q := by
      intro hs
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hq).1,hs⟩,(mem_filter.mp hq).2⟩)
    exact not_sqfree_denominator_zero hSq
  rw [←he]
  have h := sum_filter_add_sum_filter_not ((sqOdds Q).filter (fun q => 1<q)) (fun q => q≤B) f
  have hE₁ : ((sqOdds Q).filter (fun q => 1<q)).filter (fun q => q≤B) =
      (sqOdds B).filter (fun q=>1<q) := by
    ext q
    simp only [mem_filter,sqOdds_mem]
    grind
  have hE₂ : ((sqOdds Q).filter (fun q => 1<q)).filter (fun q=> ¬q≤B) =
      (sqOdds Q).filter (fun q=>B<q) := by
    ext q
    simp only [mem_filter,not_le]
    grind
  rw [hE₁,hE₂] at h
  exact h.symm

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angularTail_split
