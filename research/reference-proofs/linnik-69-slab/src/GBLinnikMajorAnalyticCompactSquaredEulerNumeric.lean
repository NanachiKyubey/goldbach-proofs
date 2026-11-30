import GBLinnikMajorAnalyticCompactSquaredEuler

open Finset Nat ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactSquaredEuler
open GBLinnikMajorAnalyticCompactPhiEuler (oddPrimesLE)
open GBLinnikMajorAnalyticCompactPhiCumulative (sqOdds)
noncomputable section

def sqRatEuler (p : ℕ) : ℚ := 1+1/((p:ℚ)-1)^2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem base_euler_rat :
    (∏ p ∈ oddPrimesLE 500,sqRatEuler p)≤1.41283 := by decide +kernel

lemma base_euler_real :
    (∏ p ∈ oddPrimesLE 500,sqEuler p)≤1.41283 := by
  have h := Rat.cast_le (K:=ℝ).mpr base_euler_rat
  push_cast [sqRatEuler] at h
  exact h

lemma telescoping_501 (n : ℕ) (h : 501≤n) :
    (∑ j ∈ Ico 501 n, 1/(((j:ℝ)-1)*((j:ℝ)-2)))=1/499-1/((n:ℝ)-2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : n<501
    · have he : n=500 := by omega
      subst n
      norm_num
    have hn : 501≤n := by omega
    rw [sum_Ico_succ_top hn,ih hn]
    push_cast
    have hn' : (501:ℝ)≤n := by exact_mod_cast hn
    have hn1 : (n:ℝ)-1≠0 := by linarith
    have hn2 : (n:ℝ)-2≠0 := by linarith
    rw [show (n:ℝ)+1-2=(n:ℝ)-1 by ring]
    field_simp [hn1,hn2]
    <;> ring

lemma sq_tail_sum (Q : ℕ) :
    (∑ p ∈ (oddPrimesLE Q).filter (fun p => 500<p), 1/((p:ℝ)-1)^2)≤1/499 := by
  by_cases h : Q<500
  · have he : (oddPrimesLE Q).filter (fun p => 500<p)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp1 := (mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hp2 := (mem_filter.mp hp).2
      omega
    rw [he,sum_empty]
    norm_num
  · have hQ : 501≤Q+1 := by omega
    let T := (oddPrimesLE Q).filter (fun p => 500<p)
    have hsub : T⊆Ico 501 (Q+1) := by
      intro p hp
      have hp1 := (mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hp2 := (mem_filter.mp hp).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    calc
      _ ≤ ∑ p ∈ T, 1/(((p:ℝ)-1)*((p:ℝ)-2)) := by
        apply sum_le_sum
        intro p hp
        have hp' : (501:ℝ)≤p := by exact_mod_cast (mem_Ico.mp (hsub hp)).1
        have h0 : 0<(p:ℝ)-1 := by linarith
        have h1 : 0<(p:ℝ)-2 := by linarith
        apply one_div_le_one_div_of_le (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith) h0.le
      _ ≤ ∑ p ∈ Ico 501 (Q+1), 1/(((p:ℝ)-1)*((p:ℝ)-2)) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have h0 : (501:ℝ)≤p := by exact_mod_cast (mem_Ico.mp hp).1
        have h1 : 0<(p:ℝ)-1 := by linarith
        have h2 : 0<(p:ℝ)-2 := by linarith
        positivity
      _ = _ - 1/((((Q+1:ℕ):ℝ))-2) := telescoping_501 _ hQ
      _ ≤ _ := by
        apply sub_le_self
        have hr : (501:ℝ)≤(Q+1:ℕ) := by exact_mod_cast hQ
        have h0 : 0<((Q+1:ℕ):ℝ)-2 := by linarith
        positivity

theorem sq_euler_cap (Q : ℕ) : (∏ p ∈ oddPrimesLE Q,sqEuler p) ≤ 1.416 := by
  let S := (oddPrimesLE Q).filter (fun p => p≤500)
  let T := (oddPrimesLE Q).filter (fun p => 500<p)
  have hP (p : ℕ) : 1≤sqEuler p := le_add_of_nonneg_right (by positivity)
  have hS : (∏ p ∈ S,sqEuler p)≤1.41283 := by
    have hs : S⊆oddPrimesLE 500 := by
      intro p hp
      have h1 := (mem_filter.mp hp).2
      have h2 := mem_filter.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨h1,(mem_primesLE.mp h2.1).2⟩,h2.2⟩
    exact (prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => (zero_le_one.trans (hP p))) (fun p _ _ => hP p)).trans base_euler_real
  have hT : (∏ p ∈ T,sqEuler p)≤499/498 := by
    unfold sqEuler
    apply (Real.prod_one_add_le_exp_sum T (f:=fun p => 1/((p:ℝ)-1)^2) (by intros; positivity)).trans
    apply (Real.exp_le_exp.mpr (sq_tail_sum Q)).trans
    convert Real.exp_bound_div_one_sub_of_interval (x:=1/499) (by norm_num) (by norm_num) using 1
    norm_num
  have he : (∏ p ∈ oddPrimesLE Q,sqEuler p) = (∏ p ∈ S,sqEuler p)*(∏ p ∈ T,sqEuler p) := by
    symm
    simpa only [S,T,not_le] using prod_filter_mul_prod_filter_not (oddPrimesLE Q) (fun p=>p≤500) sqEuler
  rw [he]
  have hT0 : 0≤∏ p ∈ T,sqEuler p := prod_nonneg fun p _ => zero_le_one.trans (hP p)
  exact (mul_le_mul hS hT hT0 (by norm_num)).trans (by norm_num)

theorem sqfree_phi2_cap (Q : ℕ) : (∑ q ∈ sqOdds Q,sqInvPhi q) ≤ 1.416 :=
  (squarefree_odd_prefix Q).trans (sq_euler_cap Q)

/-- Truncation of the absolute Euler sum, valid uniformly above any exact prefix. -/
theorem sqfree_phi2_tail {B Q : ℕ} (hBQ : B≤Q) :
    (∑ q ∈ (sqOdds Q).filter (fun q => B<q),sqInvPhi q) ≤
      1.416 - ∑ q ∈ sqOdds B,sqInvPhi q := by
  have he : (sqOdds Q).filter (fun q => q≤B)=sqOdds B := by
    ext q
    simp only [mem_filter,GBLinnikMajorAnalyticCompactPhiCumulative.sqOdds_mem]
    grind
  have h := sum_filter_add_sum_filter_not (sqOdds Q) (fun q => q≤B) sqInvPhi
  rw [he] at h
  simp only [not_le] at h
  linarith only [sqfree_phi2_cap Q,h]

end
end GBLinnikMajorAnalyticCompactSquaredEuler
#print axioms GBLinnikMajorAnalyticCompactSquaredEuler.sqfree_phi2_tail
