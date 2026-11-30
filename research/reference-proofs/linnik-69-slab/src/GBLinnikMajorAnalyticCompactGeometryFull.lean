import GBLinnikMajorAnalyticCompactRowsQTransfer
import GBLinnikMajorAnalyticCompactGeometryOne

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactGeneralCharge
open GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompletedZeros

theorem actual_major_with_tail (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let q := exactQ i N
    let B := major q L
    let M := model N q L
    let T := 2*(∑ j : Fin ((q+1)/2), tailModel (N:=N) (exactDelta i N) (reduced (2*j.val+1)))
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.1:ℝ) := by
  intro L q B M T
  have h0 := actual_major_exact i hi hN hHi hGRH w hw
  have ⟨hn,_,_,_,_⟩ := item_good i hi
  have ⟨h1,h2,h3⟩ := exactQ_bounds i hi hN hHi
  obtain ⟨hL,hD,_⟩ := exact_delta_bounds i hi hN hHi
  obtain ⟨_,_,hRadius,_⟩ := exact_radius_scales i hi hN hHi
  have hc : ∀ (j : Fin ((q+1)/2)) a, a∈reduced (2*j.val+1) → a.val.Coprime (2*j.val+1) := by
    intro j a ha
    letI : NeZero (2*j.val+1) := ⟨by omega⟩
    exact mem_reduced.mp ha
  have ht := tail_odd_twins (hn.trans hN) (hL.trans_le hD) hRadius (fun j => reduced (2*j.val+1)) hc
  have hB : T/((3/4:ℝ)*N) ≤ modelCap q*betaUnit (exactDelta i N) := by
    rw [show ((3/4:ℝ)*N)=3*N/4 by ring]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · unfold modelCap
      rw [show Real.log (q:ℝ)/2=(1/2)*Real.log (q:ℝ) by ring]
      exact GBLinnikMajorAnalyticCompactPhiNumeric.modelWeight_sum_le (h1.trans_le h2)
    · have hpos : 0≤exactDelta i N := by linarith only [hL,hD]
      unfold betaUnit
      positivity
  exact (add_le_add_right hB _).trans h0

theorem actual_one_with_tail (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let B := major 1 L
    let M := model N 1 L
    let T := 2*tailModel (N:=N) (exactDelta i N) (reduced 1)
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.2:ℝ) := by
  exact (add_le_add_right (exact_tail_one i hi hN hHi (reduced 1)) _).trans
    (actual_major_one i hi hN hHi hGRH w hw)

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_major_with_tail
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_one_with_tail
