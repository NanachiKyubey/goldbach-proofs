import GBLinnikFejerLagExact

open Finset
noncomputable section
namespace GBLinnikFejerLagExact
open GBLinnikFejerLag GBLinnikWeights

def edge (K i : ℕ) : ℝ :=
  if i=0 ∨ i=K-1 then 1 else if i=1 ∨ i=K-2 then 2 else 3

theorem edge_wf {K i : ℕ} (hK : 4≤K) (hi : i<K) :
    edge K i = 3*wf K (i+1) := by
  have h0 : i=0 ↔ i+1=1 := by omega
  have h1 : i=K-1 ↔ i+1=K := by omega
  have h2 : i=1 ↔ i+1=2 := by omega
  have h3 : i=K-2 ↔ i+1+1=K := by omega
  unfold edge wf
  simp only [h0,h1,h2,h3]
  split_ifs <;> norm_num

private def bump (i j : ℕ) : ℝ := if i=j then 1 else 0

private theorem bump_sum {n j : ℕ} (hj : j<n) : (∑ i∈range n,bump i j)=1 := by
  unfold bump
  rw [Finset.sum_ite_eq']
  simp [hj]

private theorem interior_formula {K s i : ℕ} (hK : 7≤K) (hs : 2≤s) (hs' : s≤K-4)
    (hi : i<K-s) :
    edge K i*edge K (i+s) =
      9-6*bump i 0-3*bump i 1-3*bump i (K-s-2)-6*bump i (K-s-1) := by
  have h0 : ¬ i=K-1 := by omega
  have h1 : ¬ i=K-2 := by omega
  have h2 : ¬ i+s=0 := by omega
  have h3 : ¬ i+s=1 := by omega
  have h4 : i+s=K-1 ↔ i=K-s-1 := by omega
  have h5 : i+s=K-2 ↔ i=K-s-2 := by omega
  unfold edge bump
  simp only [h0,h1,h2,h3,h4,h5,or_false,false_or]
  split_ifs <;> first | omega | norm_num

private theorem first_formula {K i : ℕ} (hK : 7≤K) (hi : i<K-1) :
    edge K i*edge K (i+1) =
      9-7*bump i 0-3*bump i 1-3*bump i (K-3)-7*bump i (K-2) := by
  have h0 : ¬ i=K-1 := by omega
  have h1 : ¬ i+1=0 := by omega
  have h2 : i+1=1 ↔ i=0 := by omega
  have h3 : i+1=K-1 ↔ i=K-2 := by omega
  have h4 : i+1=K-2 ↔ i=K-3 := by omega
  unfold edge bump
  simp only [h0,h1,h2,h3,h4,or_false,false_or]
  split_ifs <;> first | omega | norm_num

def W9 (K s : ℕ) : ℕ :=
  if s=1 then 9*(K-2)-11
  else if s≤K-4 then 9*(K-2-s)
  else if s=K-3 then 10 else if s=K-2 then 4 else 1

set_option maxHeartbeats 1500000 in
theorem edge_corr {K s : ℕ} (hK : 7≤K) (hs : 0<s) (hs' : s<K) :
    (∑ i∈range (K-s), edge K i*edge K (i+s)) = (W9 K s:ℝ) := by
  by_cases h : s=1
  · subst s
    simp only [W9,if_pos rfl]
    rw [sum_congr rfl (fun i hi => first_formula hK (mem_range.mp hi))]
    simp_rw [sum_sub_distrib, ←Finset.mul_sum]
    rw [bump_sum (by omega : 0<K-1),bump_sum (by omega : 1<K-1),
      bump_sum (by omega : K-3<K-1),bump_sum (by omega : K-2<K-1)]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast [Nat.cast_sub (by omega : 1≤K),Nat.cast_sub (by omega : 2≤K),
      Nat.cast_sub (by omega : 11≤9*(K-2))]
    ring
  · by_cases hS : s≤K-4
    · simp only [W9,if_neg h,if_pos hS]
      rw [sum_congr rfl (fun i hi => interior_formula hK (by omega) hS (mem_range.mp hi))]
      simp_rw [sum_sub_distrib, ←Finset.mul_sum]
      rw [bump_sum (by omega : 0<K-s),bump_sum (by omega : 1<K-s),
        bump_sum (by omega : K-s-2<K-s),bump_sum (by omega : K-s-1<K-s)]
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      push_cast [Nat.cast_sub (by omega : s≤K),Nat.cast_sub (by omega : 2≤K),
        Nat.cast_sub (by omega : s≤K-2)]
      ring
    · have hh : s=K-3 ∨ s=K-2 ∨ s=K-1 := by omega
      rcases hh with hh|hh|hh <;> subst s
      · rw [show K-(K-3)=3 by omega]
        simp only [W9,if_neg (by omega : K-3≠1),if_neg (by omega : ¬K-3≤K-4),if_pos rfl]
        norm_num [sum_range_succ,edge,show (0:ℕ)+ (K-3)=K-3 by omega,
          show (1:ℕ)+(K-3)=K-2 by omega,show (2:ℕ)+(K-3)=K-1 by omega]
        split_ifs <;> first | omega | norm_num
      · rw [show K-(K-2)=2 by omega]
        simp only [W9,if_neg (by omega : K-2≠1),if_neg (by omega : ¬K-2≤K-4),
          if_neg (by omega : K-2≠K-3),if_pos rfl]
        norm_num [sum_range_succ,edge,show (0:ℕ)+(K-2)=K-2 by omega,
          show (1:ℕ)+(K-2)=K-1 by omega]
        split_ifs <;> first | omega | norm_num
      · rw [show K-(K-1)=1 by omega]
        simp only [W9,if_neg (by omega : K-1≠1),if_neg (by omega : ¬K-1≤K-4),
          if_neg (by omega : K-1≠K-3),if_neg (by omega : K-1≠K-2)]
        norm_num [sum_range_succ,edge,show (0:ℕ)+(K-1)=K-1 by omega]

theorem cw_exact {K s : ℕ} (hK : 7≤K) (hs : 0<s) (hs' : s<K) :
    cw K s = 2*(W9 K s:ℝ)/(9*((K-2:ℕ):ℝ)^2) := by
  rw [cw_positive_eq hs]
  have he (i : ℕ) (hi : i ∈ range (K-s)) :
      natWeight K i*natWeight K (i+s) =
        (edge K i*edge K (i+s))/(9*((K-2:ℕ):ℝ)^2) := by
    have hk := mem_range.mp hi
    rw [edge_wf (by omega : 4≤K) (by omega : i<K),
      edge_wf (by omega : 4≤K) (by omega : i+s<K)]
    unfold natWeight
    ring
  rw [sum_congr rfl he,←Finset.sum_div,edge_corr hK hs hs']
  ring

theorem cw_exact_zero {K : ℕ} (hK : 7≤K) :
    cw K 0 = ((9*K-26:ℕ):ℝ)/(9*((K-2:ℕ):ℝ)^2) := by
  have eq : cw K 0=∑ i : Fin K, weight K i * weight K i := by
    unfold cw lagPairs
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [lag_zero_iff]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq]
    simp
  rw [eq]
  change (∑ i : Fin K, natWeight K i.val * natWeight K i.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => natWeight K i*natWeight K i)]
  have hE (i : ℕ) (hi : i∈range K) : natWeight K i*natWeight K i =
      (edge K i)^2/(9*((K-2:ℕ):ℝ)^2) := by
    rw [edge_wf (by omega) (mem_range.mp hi)]
    unfold natWeight
    ring
  rw [sum_congr rfl hE,←Finset.sum_div]
  congr 1
  have hPt (i : ℕ) (hi : i∈range K) : (edge K i)^2 =
      9-8*bump i 0-5*bump i 1-5*bump i (K-2)-8*bump i (K-1) := by
    have h := mem_range.mp hi
    unfold edge bump
    split_ifs <;> first | omega | norm_num
  rw [sum_congr rfl hPt]
  simp_rw [sum_sub_distrib,←Finset.mul_sum]
  rw [bump_sum (by omega : 0<K),bump_sum (by omega : 1<K),
    bump_sum (by omega : K-2<K),bump_sum (by omega : K-1<K)]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast [Nat.cast_sub (by omega : 26≤9*K)]
  ring

#print axioms edge_corr
#print axioms cw_exact
#print axioms cw_exact_zero
end GBLinnikFejerLagExact
