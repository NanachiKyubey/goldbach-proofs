import GBLinnikAngularMomentBudgetCaps
import GBLinnikAngularMomentQCharge
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikMajorAnalyticCompactGeometryPull

theorem collect_moment_caps {N K d : ℕ}
    (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K≤(101/800)*(N:ℝ)) (U : ℕ→ℚ)
    (hrows : ∀ q ∈ momentSet K, momentCharge K d q≤U q)
    (hU : ∑ q ∈ momentSet K, U q ≤ momQ K d) :
    ∑ q ∈ momentSet K, actualQ N K d q ≤ (momQ K d:ℝ) := by
  have hm : ∑ q ∈ momentSet K, actualQ N K d q ≤ ∑ q ∈ momentSet K, (U q:ℝ) := by
    apply sum_le_sum
    intro q hq
    have hq3 : 3≤q := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    exact (momentCharge_sound hN hK hd (by omega) hC).trans ((Rat.cast_le (K:=ℝ)).mpr (hrows q hq))
  have h := (Rat.cast_le (K:=ℝ)).mpr hU
  push_cast at h
  exact hm.trans h

theorem collect_trig_caps {N K d : ℕ}
    (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K≤(101/800)*(N:ℝ)) (U : ℕ→ℚ)
    (hrows : ∀ q ∈ trigSet K, qCharge K d q≤U q)
    (hU : ∑ q ∈ trigSet K, U q ≤ trigQ K d) :
    ∑ q ∈ trigSet K, actualQ N K d q ≤ (trigQ K d:ℝ) := by
  have hm : ∑ q ∈ trigSet K, actualQ N K d q ≤ ∑ q ∈ trigSet K, (U q:ℝ) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨hq3,hq'⟩ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1)
    have hq2 : q ≤ 2000 := hq'.trans (by unfold cutoffFor; split <;> decide)
    exact (qCharge_sound hN hK hd hq3 hq2 hC).trans ((Rat.cast_le (K:=ℝ)).mpr (hrows q hq))
  have h := (Rat.cast_le (K:=ℝ)).mpr hU
  push_cast at h
  exact hm.trans h

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.collect_moment_caps
