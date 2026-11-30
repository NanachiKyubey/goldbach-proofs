import GBLinnikMajorAnalyticCompactMersenneTailBound

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactSquaredEuler

noncomputable section
set_option maxHeartbeats 800000

lemma D_subtract_support {B h : ℕ} (hB : B≤2048) (h0 : 0<h) (hOdd : Odd h) :
    ((smallRad 2048 h).divisors.filter (fun d => d≤B)) =
      (sqOdds B).filter (fun d => d∣h) := by
  have hRad : Squarefree (smallRad 2048 h) := smallRad_sqfree 2048 h
  have hradD : smallRad 2048 h∣h :=
    (smallRad_dvd_rad _ _).trans (Nat.prod_primeFactors_dvd h)
  ext d
  simp only [mem_filter,Nat.mem_divisors,sqOdds_mem]
  constructor
  · rintro ⟨⟨hd,_⟩,hdB⟩
    have hDh := hd.trans hradD
    have hv : 0<d := Nat.pos_of_dvd_of_pos hDh h0
    have hO : Odd d := Nat.not_even_iff_odd.mp fun he =>
      (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hDh))
    exact ⟨⟨hv,hdB,hO,hRad.squarefree_of_dvd hd⟩,hDh⟩
  · rintro ⟨⟨hD,hdB,_,hq⟩,hDh⟩
    refine ⟨⟨?_,hRad.ne_zero⟩,hdB⟩
    unfold smallRad
    nth_rw 1 [←Nat.prod_primeFactors_of_squarefree hq]
    apply Finset.prod_dvd_prod_of_subset
    intro d hd
    obtain ⟨hp,hdD,_⟩ := Nat.mem_primeFactors.mp hd
    exact smallPrime_mem h0.ne' |>.mpr ⟨hp,hdD.trans hDh,((Nat.le_of_dvd hD hdD).trans hdB).trans hB⟩

lemma mersenne_pos {s : ℕ} (hs : 0<s) : 0<(2:ℕ)^s-1 := by
  have he : 2^1≤(2:ℕ)^s := Nat.pow_le_pow_right (by norm_num) hs
  exact Nat.sub_pos_of_lt ((show 1<(2:ℕ)^1 by norm_num).trans_le he)

lemma mersenne_odd {s : ℕ} (hs : 0<s) : Odd ((2:ℕ)^s-1) := by
  have he : Even ((2:ℕ)^s) := even_iff_two_dvd.mpr (dvd_pow_self _ hs.ne')
  obtain ⟨a,ha⟩ := he
  have hb := mersenne_pos hs
  exact ⟨a-1,by omega⟩

/-- Efficient rational replay formula: only a small-prime product and a
subtraction over d≤B are needed, never enumerate divisors of a large Mersenne. -/
theorem absLagCap_small_replay {B s : ℕ} (hB : B≤2048) (hs : 0<s) :
    absLagCap B s =
      1.416*(∏ p∈smallPrimes 2048 (2^s-1), (1+invPhi p))*(1+1/(2047:ℝ))^(s/11) -
        ∑ d ∈ (sqOdds B).filter (fun d => d∣2^s-1), invPhi d*sqPhiPref (B/d) := by
  let R := smallRad 2048 (2^s-1)
  have hS : Squarefree R := smallRad_sqfree _ _
  have hP := D_subtract_support hB (mersenne_pos hs) (mersenne_odd hs)
  change (R.divisors.filter (fun d => d≤B))=_ at hP
  have hSupp : (∑ d∈R.divisors,invPhi d*sqPhiPref (B/d)) =
      ∑ d∈R.divisors.filter (fun d => d≤B),invPhi d*sqPhiPref (B/d) := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro d hd hnd
    have hl : B<d := by simpa only [mem_filter,hd,true_and,not_le] using hnd
    have he : B/d=0 := Nat.div_eq_of_lt hl
    rw [he]
    unfold sqPhiPref sqOdds odds
    simp
  unfold absLagCap
  change (∑ d∈R.divisors,invPhi d*(1.416-sqPhiPref (B/d)))+_ = _
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hSupp,hP]
  have he := inverse_divisor_euler hS
  change _ = ∏ p∈R.primeFactors,_ at he
  rw [smallRad_primeFactors] at he
  rw [he]
  ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.absLagCap_small_replay
