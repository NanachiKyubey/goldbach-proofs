import GBLinnikMajorAnalyticCompactMersennePartial
import GBLinnikMajorAnalyticCompactSquaredEulerNumeric

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactSquaredEuler

noncomputable section

def sqPhiPref (B : ℕ) : ℝ := ∑ n∈sqOdds B,sqInvPhi n

def absLagCap (B s : ℕ) : ℝ :=
  let R := smallRad 2048 (2^s-1)
  (∑ d∈R.divisors, invPhi d*(1.416-sqPhiPref (B/d))) +
  1.416*(∑ d∈R.divisors,invPhi d)*((1+1/(2047:ℝ))^(s/11)-1)

lemma sqPhiPref_nonneg (B : ℕ) : 0≤sqPhiPref B := by
  unfold sqPhiPref
  exact sum_nonneg fun p _ => sq_nonneg (invPhi p)

lemma invPhi_nonneg (d : ℕ) : 0 ≤ invPhi d := by rw [invPhi_apply]; positivity

theorem abs_lag_upper {B Q s : ℕ} (hBQ : B≤Q) (hs : 0<s) (hs2 : s≤138) :
    (∑ q ∈ (sqOdds Q).filter (fun q => B<q),|ramScore q (2^s-1)|) ≤ absLagCap B s := by
  let h : ℕ := 2^s-1
  let R := smallRad 2048 h
  let J := rad h
  let F := fun d : ℕ => invPhi d*(1.416-sqPhiPref (B/d))
  have h0 : 0<h := by
    have hs0 : 2^1≤(2:ℕ)^s := Nat.pow_le_pow_right (by norm_num) hs
    unfold h
    omega
  have he₁ : (∑ q ∈ (sqOdds Q).filter (fun q => B<q),|ramScore q h|) ≤
      ∑ d ∈ oddD h Q,F d := by
    apply (ram_tail_convolution B Q h h0).trans
    apply sum_le_sum
    intro d _
    apply mul_le_mul_of_nonneg_left _ (invPhi_nonneg d)
    exact sqfree_phi2_tail (Nat.div_le_div_right hBQ)
  have hDJ : oddD h Q⊆J.divisors := by
    intro d hd
    obtain ⟨hm,_,_,hq⟩ := mem_filter.mp hd
    have hD := Nat.dvd_of_mem_divisors hm
    have hRad : Squarefree J := Nat.squarefree_prod_primeFactors h
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hRad.ne_zero⟩
    unfold J rad
    nth_rw 1 [←Nat.prod_primeFactors_of_squarefree hq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hD h0.ne')
  have hF (d : ℕ) : 0 ≤ F d := by
    unfold F
    apply mul_nonneg (invPhi_nonneg d)
    apply sub_nonneg.mpr
    exact sqfree_phi2_cap _
  refine he₁.trans ((sum_le_sum_of_subset_of_nonneg hDJ (fun d _ _ => hF d)).trans ?_)
  have hR : R∣J := smallRad_dvd_rad 2048 h
  have hJ : Squarefree J := Nat.squarefree_prod_primeFactors h
  have hR' : Squarefree R := smallRad_sqfree 2048 h
  have hEq : (J.divisors.filter (fun d => d∣R))=R.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hR'.ne_zero⟩,fun h => ⟨⟨h.1.trans hR,hJ.ne_zero⟩,h.1⟩⟩
  have hS := sum_filter_add_sum_filter_not J.divisors (fun d => d∣R) F
  rw [hEq] at hS
  rw [←hS]
  have hTail : (∑ d ∈ (J.divisors.filter (fun d => ¬d∣R)),F d) ≤
      1.416*(∑ d ∈ (J.divisors.filter (fun d => ¬d∣R)),invPhi d) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d _
    unfold F
    rw [mul_comm (1.416:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sqPhiPref_nonneg _)) (invPhi_nonneg d)
  have hLarge := mersenne_variable_divisor_mass hs
  unfold absLagCap
  change _ ≤ (∑ d∈R.divisors,F d)+_
  apply add_le_add_right
  exact hTail.trans ((mul_le_mul_of_nonneg_left hLarge (by norm_num : (0:ℝ)≤1.416)).trans_eq (by ring))

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.abs_lag_upper
