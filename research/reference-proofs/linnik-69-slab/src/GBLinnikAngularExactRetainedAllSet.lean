import GBLinnikAngularExactRetainedFirstSums
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularMomentHistogram GBLinnikAngularFiniteRadii

lemma trigSet_early {K : ℕ} (h : K<96) : trigSet K=retainedFirst := by
  rw [←first_retained_eq]
  unfold trigSet cutoffFor
  rw [if_pos h]
  rfl

lemma trigSet_late {K : ℕ} (h : 96≤K) :
    trigSet K=retainedFirst.filter (·≤(255:ℕ)) := by
  rw [←first_retained_eq]
  ext q
  unfold trigSet cutoffFor cutSet
  rw [if_neg (not_lt.mpr h),if_pos (by decide : 71<96)]
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨h3,h255⟩,hS⟩,hR⟩
    exact ⟨⟨⟨⟨h3,h255.trans (by decide)⟩,hS⟩,hR⟩,h255⟩
  · rintro ⟨⟨⟨⟨h3,_⟩,hS⟩,hR⟩,h255⟩
    exact ⟨⟨⟨h3,h255⟩,hS⟩,hR⟩

theorem actual_trig_from_caps {N K d : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K≤(101/800)*(N:ℝ)) (cap : ℕ→ℚ)
    (hcap : ∀ q∈trigSet K, qCharge K d q ≤ cap q)
    (hsum : ∑ q∈trigSet K, cap q ≤ trigQ K d) :
    (∑ q∈trigSet K, actualQ N K d q) ≤ (trigQ K d : ℝ) := by
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hsum)
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hL,hQ⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hc : cutoffFor K≤2000 := by unfold cutoffFor; split <;> decide
  exact (qCharge_sound hN hK hd hL (hQ.trans hc) hC).trans ((Rat.cast_le (K:=ℝ)).mpr (hcap q hq))

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.actual_trig_from_caps
