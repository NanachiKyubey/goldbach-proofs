import GBLinnikMajorAnalyticCompactPhiEuler

open Finset Nat ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactPhiNumeric
open GBLinnikMajorAnalyticCompactPhiEuler
open GBLinnikMajorAnalyticCompactPhiCumulative
noncomputable section

def ratWeight (p : ℕ) : ℚ := 1+1/((p:ℚ)*((p:ℚ)-1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_euler_rat :
    (∏ p ∈ oddPrimesLE 500, ratWeight p) ≤ 1.2954 := by decide +kernel

lemma small_euler :
    (∏ p ∈ oddPrimesLE 500, eulerWeight p) ≤ 1.2954 := by
  have h := Rat.cast_le (K:=ℝ).mpr small_euler_rat
  push_cast [ratWeight] at h
  exact h

lemma telescoping_sum (n : ℕ) (h : 501≤n) :
    (∑ j ∈ Ico 501 n, 1/((j:ℝ)*((j:ℝ)-1))) = 1/500-1/((n:ℝ)-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn : n<501
      · have hEq : n=500 := by omega
        subst n
        norm_num
      have hn : 501≤n := by omega
      rw [sum_Ico_succ_top hn,ih hn]
      push_cast
      have hn' : (501:ℝ)≤n := by exact_mod_cast hn
      have hn0 : (n:ℝ)≠0 := by linarith
      have hn1 : (n:ℝ)-1≠0 := by linarith
      field_simp [hn0,hn1]
      <;> ring

lemma tail_sum (Q : ℕ) :
    (∑ p ∈ (oddPrimesLE Q).filter (fun p => 500<p), 1/((p:ℝ)*((p:ℝ)-1))) ≤ 1/500 := by
  classical
  by_cases h : Q<500
  · have he : (oddPrimesLE Q).filter (fun p => 500<p)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp₁ := (mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hp₂ := (mem_filter.mp hp).2
      omega
    rw [he,sum_empty]
    norm_num
  · have hQ : 501≤Q+1 := by omega
    have hsub : (oddPrimesLE Q).filter (fun p => 500<p) ⊆ Ico 501 (Q+1) := by
      intro p hp
      have hp₁ := (mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hp₂ := (mem_filter.mp hp).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/((p:ℝ)*((p:ℝ)-1))) hsub (by
      intro p hp _
      have hp₁ : (501:ℝ)≤p := by exact_mod_cast (mem_Ico.mp hp).1
      have hp₂ : 0≤(p:ℝ)-1 := by linarith
      positivity)
    rw [telescoping_sum _ hQ] at hh
    apply hh.trans
    have hQ' : (500:ℝ)≤Q := by exact_mod_cast (show 500≤Q by omega)
    apply sub_le_self
    push_cast
    simp only [add_sub_cancel_right]
    positivity

theorem euler_cap (Q : ℕ) :
    (∏ p ∈ oddPrimesLE Q, eulerWeight p) ≤ 1.298 := by
  classical
  let S := (oddPrimesLE Q).filter (fun p => p≤500)
  let T := (oddPrimesLE Q).filter (fun p => 500<p)
  have hS : (∏ p ∈ S,eulerWeight p)≤1.2954 := by
    have hs : S⊆oddPrimesLE 500 := by
      intro p hp
      have h₁ := (mem_filter.mp hp).2
      have h₂ := mem_filter.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨h₁,(mem_primesLE.mp h₂.1).2⟩,h₂.2⟩
    apply (prod_le_prod_of_subset_of_one_le₀ hs ?_ ?_).trans small_euler
    · intro p hp
      exact zero_le_one.trans (eulerWeight_ge_one ((mem_primesLE.mp (mem_filter.mp (hs hp)).1).2))
    · intro p hp _
      exact eulerWeight_ge_one ((mem_primesLE.mp (mem_filter.mp hp).1).2)
  have hT : (∏ p ∈ T,eulerWeight p)≤500/499 := by
    unfold eulerWeight
    have he := Real.prod_one_add_le_exp_sum T (f:=fun p => 1/((p:ℝ)*((p:ℝ)-1))) (by
      intro p
      by_cases h : p≤1
      · have h' : p=0∨p=1 := by omega
        rcases h' with rfl|rfl <;> norm_num
      · have hp : 1<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
        positivity)
    apply he.trans
    have hB := Real.exp_le_exp.mpr (tail_sum Q)
    apply hB.trans
    convert Real.exp_bound_div_one_sub_of_interval (x:=1/500) (by norm_num) (by norm_num) using 1
    norm_num
  have hT0 : 0≤∏ p ∈ T,eulerWeight p := by
    apply prod_nonneg
    intro p hp
    exact zero_le_one.trans (eulerWeight_ge_one ((mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2))
  have hEq : (∏ p ∈ oddPrimesLE Q,eulerWeight p) = (∏ p ∈ S,eulerWeight p)*(∏ p ∈ T,eulerWeight p) := by
    symm
    simpa only [S,T,not_le] using prod_filter_mul_prod_filter_not (oddPrimesLE Q) (fun p=>p≤500) eulerWeight
  rw [hEq]
  exact (mul_le_mul hS hT hT0 (by norm_num)).trans (by norm_num)

theorem cumulative_model_numeric {Q : ℕ} (hQ : 0<Q) :
    (∑ n ∈ sqOdds Q, GBLinnikMajorAnalyticCompactPhi.invPhi n) ≤
      1.298*(1+(1/2)*Real.log (Q:ℝ)) := by
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  exact (cumulative hQ).trans (mul_le_mul_of_nonneg_right
    ((finite_euler_bound Q).trans (euler_cap Q)) (by linarith [Real.log_nonneg hQ']))

open GBLinnikMajorAnalyticCompactModelEnergy (modelWeight)

/-- The exact combined model mass and beta-tail multiplicity is below the
rationally stronger 1.298 Euler bound times the manuscript odd harmonic term. -/
theorem modelWeight_sum_le {Q : ℕ} (hQ : 0<Q) :
    (∑ j : Fin ((Q+1)/2),modelWeight (2*j.val+1)) ≤ 1.298*(1+(1/2)*Real.log (Q:ℝ)) := by
  classical
  have h₁ : (∑ j : Fin ((Q+1)/2),modelWeight (2*j.val+1)) =
      ∑ j ∈ range ((Q+1)/2),modelWeight (2*j+1) := by
    exact Fin.sum_univ_eq_sum_range (fun j => modelWeight (2*j+1)) _
  have h₂ : (∑ j ∈ range ((Q+1)/2),modelWeight (2*j+1)) = ∑ n ∈ odds Q, modelWeight n := by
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
      rfl
  have h₃ : (∑ n ∈ odds Q,modelWeight n) = ∑ n ∈ sqOdds Q, GBLinnikMajorAnalyticCompactPhi.invPhi n := by
    unfold sqOdds
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold modelWeight GBLinnikMajorAnalyticCompactPhi.invPhi
    rfl
  rw [h₁,h₂,h₃]
  exact cumulative_model_numeric hQ


end
end GBLinnikMajorAnalyticCompactPhiNumeric
#print axioms GBLinnikMajorAnalyticCompactPhiNumeric.cumulative_model_numeric

#print axioms GBLinnikMajorAnalyticCompactPhiNumeric.modelWeight_sum_le
