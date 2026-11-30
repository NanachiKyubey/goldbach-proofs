import GBLinnikEnergyPairCaps
import GBLinnikOddRamanujanSelberg
import GBLinnikMajorAnalyticCompactMersenneReplay

open Finset MeasureTheory Filter Topology Real
noncomputable section
namespace GBLinnikEnergySingularLink
open GBLinnikEnergySubtract GBLinnikEnergyPairCaps GBLinnikFejerLag
open GBLinnikWeightedCorrelation GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)

theorem model_prefix (Q h : ℕ) :
    signedModel Q h = ∑ q∈sqOdds Q, ramScore q h := by
  unfold signedModel sqOdds
  rw [Finset.sum_filter]
  have he (q : ℕ) :
      ‖moebiusRatio q‖^2*(ram q (h:ℤ)).re =
        if Squarefree q then ramScore q h else 0 := by
    by_cases hq : Squarefree q
    · rw [if_pos hq,sqfree_ratio_sq hq]
      unfold ramScore
      ring
    · simp [hq,moebiusRatio,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  let f := fun q : ℕ => ‖moebiusRatio q‖^2 * (ram q (h:ℤ)).re
  change (∑ j : Fin ((Q+1)/2), f (2*j.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (2*j+1))]
  apply Finset.sum_nbij' (fun j => 2*j+1) (fun n => n/2)
  · intro j hj
    have h := mem_range.mp hj
    exact odds_mem.mpr ⟨by omega,by omega,⟨j,by omega⟩⟩
  · intro n hn
    obtain ⟨h0,h1,⟨k,hk⟩⟩ := odds_mem.mp hn
    apply mem_range.mpr
    omega
  · intro j hj
    omega
  · intro n hn
    obtain ⟨_,_,⟨k,hk⟩⟩ := odds_mem.mp hn
    omega
  · intro j hj
    exact he (2*j+1)

theorem diffFreq_eq {K : ℕ} (i j : Fin K) :
    diffFreq i j = 2^(min i.val j.val+1+lag i j)-2^(min i.val j.val+1) := by
  unfold diffFreq freq lag
  by_cases h : i.val ≤ j.val
  · rw [max_eq_right (Nat.pow_le_pow_right (by omega : 0<2) (by omega : i.val+1≤j.val+1)),
      min_eq_left (Nat.pow_le_pow_right (by omega : 0<2) (by omega : i.val+1≤j.val+1)),
      max_eq_right h,min_eq_left h,show i.val+1+(j.val-i.val)=j.val+1 by omega]
  · have h' : j.val ≤ i.val := by omega
    rw [max_eq_left (Nat.pow_le_pow_right (by omega : 0<2) (by omega : j.val+1 ≤ i.val+1)),
      min_eq_right (Nat.pow_le_pow_right (by omega : 0<2) (by omega : j.val+1 ≤ i.val+1)),
      max_eq_left h',min_eq_right h',show j.val+1+(i.val-j.val)=i.val+1 by omega]

private theorem ramScore_lag {K q : ℕ} (i j : Fin K) (hq : Squarefree q) (ho : Odd q) :
    ramScore q (diffFreq i j) = ramScore q (2^(lag i j)-1) := by
  unfold ramScore
  rw [diffFreq_eq,ram_shift_lag hq ho]

theorem model_lag {K : ℕ} (Q : ℕ) (i j : Fin K) :
    signedModel Q (diffFreq i j) = signedModel Q (2^(lag i j)-1) := by
  rw [model_prefix,model_prefix]
  apply sum_congr rfl
  intro q hq
  obtain ⟨_,_,ho,hs⟩ := sqOdds_mem.mp hq
  exact ramScore_lag i j hs ho

theorem series_lag {K : ℕ} (i j : Fin K) :
    oddRamSeries (diffFreq i j) = oddRamSeries (2^(lag i j)-1) := by
  unfold oddRamSeries
  apply tsum_congr
  intro q
  unfold oddRamTerm
  split
  · rename_i hp
    exact ramScore_lag i j hp.2 hp.1
  · rfl

private theorem prefix_tendsto {h : ℕ} (hh : 0<h) :
    Tendsto (fun Q : ℕ => ∑ q∈sqOdds Q, ramScore q h) atTop (𝓝 (oddRamSeries h)) := by
  have hl := (oddRamTerm_summable hh).hasSum
  let F (Q : ℕ) := range (Q+1)
  have hF : Tendsto F atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range s
    filter_upwards [eventually_ge_atTop k] with p hp
    exact hk.trans (range_mono (by omega : k≤p+1))
  apply (hl.comp hF).congr'
  filter_upwards with Q
  change (∑ q∈range (Q+1), oddRamTerm h q)=_
  have he : ((range (Q+1)).filter (fun q => Odd q ∧ Squarefree q)) = sqOdds Q := by
    ext n
    simp only [mem_filter,mem_range,sqOdds_mem]
    constructor
    · intro hx
      exact ⟨Nat.pos_of_ne_zero hx.2.2.ne_zero, by omega, hx.2⟩
    · intro hx
      exact ⟨by omega, hx.2.2⟩
  rw [←he,sum_filter]
  rfl

theorem tail_bound {Q B s : ℕ} (hBQ : B≤Q) (hs : 0<s) (hs' : s≤138) :
    |oddRamSeries (2^s-1)-signedModel Q (2^s-1)| ≤ absLagCap B s := by
  let h : ℕ := 2^s-1
  let W := fun X : ℕ => ∑ q∈sqOdds X, ramScore q h
  have h0 : 0<h := mersenne_pos hs
  have hm : Tendsto (fun X=>|W X-W Q|) atTop (𝓝 |oddRamSeries h-W Q|) :=
    (prefix_tendsto h0 |>.sub tendsto_const_nhds).abs
  rw [model_prefix]
  apply le_of_tendsto hm
  filter_upwards [eventually_ge_atTop Q] with X hX
  have hSub : (sqOdds X).filter (fun q=>q≤Q)=sqOdds Q := by
    ext q
    simp only [mem_filter,sqOdds_mem]
    exact ⟨fun ⟨⟨h0,h1,h2,h3⟩,h4⟩ => ⟨h0,h4,h2,h3⟩,
      fun ⟨h0,h1,h2,h3⟩ => ⟨⟨h0,h1.trans hX,h2,h3⟩,h1⟩⟩
  have hSplit := sum_filter_add_sum_filter_not (sqOdds X) (fun q=>q≤Q) (fun q=>ramScore q h)
  rw [hSub] at hSplit
  simp only [not_le] at hSplit
  change |W X-W Q|≤_
  unfold W
  rw [←hSplit,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : (sqOdds X).filter (fun q=>Q<q) ⊆ (sqOdds X).filter (fun q=>B<q) :=
    fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,hBQ.trans_lt (mem_filter.mp hq).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => abs_nonneg _)).trans
    (abs_lag_upper (hBQ.trans hX) hs hs')

#print axioms tail_bound
#print axioms series_lag
end GBLinnikEnergySingularLink
