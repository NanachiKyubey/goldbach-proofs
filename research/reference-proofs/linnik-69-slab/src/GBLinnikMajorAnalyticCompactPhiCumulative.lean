import GBLinnikMajorAnalyticCompactPhi
import GBLinnikMajorAnalyticCompactOddHarmonic

open Finset Nat
namespace GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactOddHarmonic
noncomputable section

def odds (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter Odd
def sqOdds (Q : ℕ) : Finset ℕ := (odds Q).filter Squarefree

lemma odds_mem {n Q : ℕ} : n∈odds Q ↔ 0<n ∧ n≤Q ∧ Odd n := by
  unfold odds
  simp only [Finset.mem_filter,mem_Icc]; change ((0<n ∧ n≤Q) ∧ Odd n) ↔ _
  tauto

lemma sqOdds_mem {n Q : ℕ} : n∈sqOdds Q ↔ 0<n ∧ n≤Q ∧ Odd n ∧ Squarefree n := by
  unfold sqOdds
  rw [Finset.mem_filter,odds_mem]
  tauto

lemma cutoff' (Q : ℕ) (hQ : 0<Q) :
    (∑ n ∈ odds Q, 1/(n:ℝ))≤1+(1/2)*Real.log (Q:ℝ) := by
  have he : (∑ j ∈ range ((Q+1)/2), 1/(2*(j:ℝ)+1)) = ∑ n ∈ odds Q, 1/(n:ℝ) := by
    apply sum_nbij' (fun j => 2*j+1) (fun n => n/2)
    · intro j hj
      have jt := mem_range.mp hj
      apply odds_mem.mpr
      exact ⟨by omega,by omega,⟨j,by omega⟩⟩
    · intro n hn
      obtain ⟨h0,hn,hOdd⟩ := odds_mem.mp hn
      obtain ⟨k,hk⟩ := hOdd
      apply mem_range.mpr
      omega
    · intro i _
      omega
    · intro n hn
      obtain ⟨_,_,hOdd⟩ := odds_mem.mp hn
      obtain ⟨k,hk⟩ := hOdd
      omega
    · intro i _
      push_cast
      rfl
  rw [← he]
  exact odd_harmonic_cutoff Q hQ

lemma divisor_factor {n : ℕ} (hn : Squarefree n) :
    invPhi n = ∑ e ∈ n.divisorsAntidiagonal, (invPhi e.1/(e.1:ℝ))*(1/(e.2:ℝ)) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne_zero
  have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  have hh := squarefree_divisor hn
  apply (mul_right_cancel₀ hn0)
  rw [Finset.sum_mul,mul_comm (invPhi n),hh]
  rw [← Nat.sum_divisorsAntidiagonal (fun d _ => invPhi d)]
  apply sum_congr rfl
  intro e he
  obtain ⟨heq,h0⟩ := Nat.mem_divisorsAntidiagonal.mp he
  have he1 : (e.1:ℝ)≠0 := by exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal he
  have he2 : (e.2:ℝ)≠0 := by exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal he
  have heq' : (e.1:ℝ)*(e.2:ℝ)=n := by exact_mod_cast heq
  field_simp [he1,he2]
  rw [mul_assoc,heq']

/-- Arithmetic part of the major-circle model mass certificate. The sole
remaining numerical Euler-product input is the finite weighted divisor sum. -/
theorem cumulative {Q : ℕ} (hQ : 0<Q) :
    (∑ n ∈ sqOdds Q, invPhi n) ≤
      (∑ d ∈ sqOdds Q, invPhi d/(d:ℝ))*(1+(1/2)*Real.log (Q:ℝ)) := by
  classical
  let S := sqOdds Q
  let T := odds Q
  let f (e : ℕ×ℕ) : ℝ := (invPhi e.1/(e.1:ℝ))*(1/(e.2:ℝ))
  have hp (e : ℕ×ℕ) : 0≤f e := by unfold f; rw [invPhi_apply]; positivity
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun n => n.divisorsAntidiagonal) := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp he).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp he').1)
  have hh : (S.biUnion fun n => n.divisorsAntidiagonal)⊆S.product T := by
    intro e he
    obtain ⟨n,hn,he'⟩ := mem_biUnion.mp he
    obtain ⟨hn0,hnQ,hnOdd,hnSq⟩ := sqOdds_mem.mp hn
    have heq : e.1*e.2=n := (Nat.mem_divisorsAntidiagonal.mp he').1
    have hu : e.1∣n := ⟨e.2,heq.symm⟩
    have hv : e.2∣n := ⟨e.1,heq.symm.trans (mul_comm _ _)⟩
    have hodd : Odd e.1 ∧ Odd e.2 := Nat.odd_mul.mp (heq.symm ▸ hnOdd)
    have he1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal he')
    have he2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal he')
    exact mem_product.mpr ⟨sqOdds_mem.mpr ⟨he1,(Nat.le_of_dvd hn0 hu).trans hnQ,hodd.1,
      hnSq.squarefree_of_dvd hu⟩,odds_mem.mpr ⟨he2,(Nat.le_of_dvd hn0 hv).trans hnQ,hodd.2⟩⟩
  calc
    _ = ∑ n ∈ S, ∑ e ∈ n.divisorsAntidiagonal, f e := by
      apply sum_congr rfl
      intro n hn
      exact divisor_factor (sqOdds_mem.mp hn).2.2.2
    _ = ∑ e ∈ (S.biUnion fun n => n.divisorsAntidiagonal), f e := (sum_biUnion hd).symm
    _ ≤ ∑ e ∈ S.product T, f e := sum_le_sum_of_subset_of_nonneg hh fun e _ _ => hp e
    _ = (∑ d ∈ S, invPhi d/(d:ℝ)) * (∑ d ∈ T, 1/(d:ℝ)) := by
      calc
        _ = ∑ x ∈ S, ∑ y ∈ T, f (x,y) := Finset.sum_product S T f
        _ = _ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro n _
          unfold f
          rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (cutoff' Q hQ)
      apply sum_nonneg
      intro n _
      rw [invPhi_apply]
      positivity

end
end GBLinnikMajorAnalyticCompactPhiCumulative
#print axioms GBLinnikMajorAnalyticCompactPhiCumulative.cumulative
