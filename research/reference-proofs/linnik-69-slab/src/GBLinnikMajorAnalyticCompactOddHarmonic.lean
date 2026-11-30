import GBLinnikMajorAnalyticCompactWeightedTail

open Finset
namespace GBLinnikMajorAnalyticCompactOddHarmonic

theorem odd_harmonic_bound (k : ℕ) (hk : 0<k) :
    (∑ j ∈ range k, 1/(2*(j:ℝ)+1))≤1+(1/2)*Real.log (2*(k:ℝ)-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h : k=0
      · simp [h]
        norm_num
      have hk0 : 0<k := Nat.pos_of_ne_zero h
      have hkr : (1:ℝ)≤k := by exact_mod_cast hk0
      have ha : 0<2*(k:ℝ)-1 := by linarith
      have hb : 0<2*(k:ℝ)+1 := by positivity
      have ht := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at ht
      have h1 : (2*(k:ℝ)-1)/(2*(k:ℝ)+1)-1 = -2/(2*(k:ℝ)+1) := by
        field_simp
        ring
      rw [h1] at ht
      have h2 : 1/(2*(k:ℝ)+1)≤(1/2)*(Real.log (2*(k:ℝ)+1)-Real.log (2*(k:ℝ)-1)) := by
        have he : -2/(2*(k:ℝ)+1) = -2*(1/(2*(k:ℝ)+1)) := by ring
        rw [he] at ht
        linarith only [ht]
      rw [sum_range_succ]
      have hs : 2*((k+1:ℕ):ℝ)-1 = 2*(k:ℝ)+1 := by push_cast; ring
      rw [hs]
      linarith only [ih hk0,h2]

theorem odd_harmonic_cutoff (Q : ℕ) (hQ : 0<Q) :
    (∑ j ∈ range ((Q+1)/2), 1/(2*(j:ℝ)+1))≤1+(1/2)*Real.log (Q:ℝ) := by
  let k := (Q+1)/2
  have hk : 0<k := by unfold k; omega
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hh : 2*k≤Q+1 := by unfold k; omega
  have hh' : 2*(k:ℝ)≤(Q:ℝ)+1 := by exact_mod_cast hh
  have hl := Real.log_le_log (show 0<2*(k:ℝ)-1 by linarith) (show 2*(k:ℝ)-1≤Q by linarith)
  exact (odd_harmonic_bound k hk).trans (by linarith)

end GBLinnikMajorAnalyticCompactOddHarmonic
#print axioms GBLinnikMajorAnalyticCompactOddHarmonic.odd_harmonic_cutoff
