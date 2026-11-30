import GBLinnikMajorAnalyticCompactRowsRadius

open Finset
namespace GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowScale
open GBLinnikMajorAnalyticCompactWeightedTail GBLinnikMajorAnalyticCompactGeneralCharge
open GBLinnikMajorAnalyticCompactModelEnergy

theorem exact_tail_all (i : Item) (hi : i ∈ certifiedItems)
    {N : ℕ} (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi)
    (s : ∀ j : Fin ((i.2.1.Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1)) :
    2*(∑ j, tailModel (N:=N) (exactDelta i N) (s j))/((3/4:ℝ)*N)≤
      modelCap i.2.1.Q*betaUnit (exactDelta i N) := by
  obtain ⟨hn,_,hq,_,_⟩ := item_good i hi
  obtain ⟨hL,hD,_⟩ := exact_delta_bounds i hi hN hHi
  obtain ⟨_,_,hRadius,_⟩ := exact_radius_scales i hi hN hHi
  have ht := tail_odd_twins (hn.trans hN) (hL.trans_le hD) hRadius s hs
  rw [show ((3/4:ℝ)*N)=3*N/4 by ring]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold modelCap
    rw [show Real.log (i.2.1.Q:ℝ)/2=(1/2)*Real.log (i.2.1.Q:ℝ) by ring]
    exact GBLinnikMajorAnalyticCompactPhiNumeric.modelWeight_sum_le hq
  · have hpos : 0≤exactDelta i N := by linarith only [hL,hD]
    unfold betaUnit
    positivity

theorem exact_tail_one (i : Item) (hi : i ∈ certifiedItems)
    {N : ℕ} (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi)
    (s : Finset (ZMod 1)) :
    2*tailModel (N:=N) (exactDelta i N) s/((3/4:ℝ)*N)≤ betaUnit (exactDelta i N) := by
  obtain ⟨hn,_,_,_,_⟩ := item_good i hi
  obtain ⟨hL,hD,_⟩ := exact_delta_bounds i hi hN hHi
  obtain ⟨_,_,hRadius,_⟩ := exact_radius_scales i hi hN hHi
  letI : NeZero 1 := ⟨by decide⟩
  have ht := tail_per_q s (fun a _ => Nat.coprime_one_right a.val) (hn.trans hN) (hL.trans_le hD) hRadius
  have hC : modelWeight 1=1 := by norm_num [modelWeight, squarefree_one]
  rw [hC,one_mul] at ht
  convert ht using 1 <;> ring

end GBLinnikMajorAnalyticCompactRowsCharge
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.exact_tail_all
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.exact_tail_one
