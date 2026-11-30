import GBLinnikMajorMoment

open Finset GBLinnikCircle GBLinnikFourier GBLinnikWeights
namespace GBLinnikMajor

theorem wf_le_one (L m : ℕ) : wf L m ≤ 1 := by
  unfold wf
  split
  · norm_num
  · split <;> norm_num

theorem wf_last (L : ℕ) : wf L L = 1/3 := by simp [wf]
theorem wf_penultimate {L : ℕ} (hL : 4 ≤ L) : wf L (L-1) = 2/3 := by
  simp [wf, show L-1 ≠ 1 by omega, show L-1 ≠ L by omega,
    show L-1+1 = L by omega]

theorem wf_geometric_sum {L : ℕ} (hL : 4 ≤ L) {b : ℝ} (hb : 1 < b) :
    (∑ i ∈ range L, wf L (i+1)*b^(i+1)) ≤
      (1/3:ℝ)*b^L + (2/3:ℝ)*b^(L-1) + b^(L-1)/(b-1) := by
  let f (i : ℕ) := wf L (i+1)*b^(i+1)
  have h : (∑ i ∈ range L, f i) =
      (∑ i ∈ range (L-2), f i) + f (L-2) + f (L-1) := by
    calc
      _ = (∑ i ∈ range ((L-2)+1+1), f i) := by exact congrArg (fun j => ∑ i ∈ range j, f i) (by omega)
      _ = _ := by rw [sum_range_succ, sum_range_succ, show L-2+1=L-1 by omega]
  change (∑ i ∈ range L, f i) ≤ _
  rw [h]
  have h₁ : f (L-1) = (1/3:ℝ)*b^L := by
    simp [f, show L-1+1=L by omega, wf_last]
  have h₂ : f (L-2) = (2/3:ℝ)*b^(L-1) := by
    simp [f, show L-2+1=L-1 by omega, wf_penultimate hL]
  rw [h₁,h₂]
  have hg : (∑ i ∈ range (L-2), f i) ≤ b^(L-1)/(b-1) := by
    calc
      _ ≤ ∑ i ∈ range (L-2), b^(i+1) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_of_le_one_left (by positivity) (wf_le_one ..)
      _ ≤ _ := by
        simp_rw [pow_succ]
        rw [← sum_mul]
        apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
        have hs := geom_sum_mul b (L-2)
        rw [mul_right_comm, hs, show L-1=L-2+1 by omega, pow_succ]
        nlinarith
  linarith

theorem moment1_le {L : ℕ} (hL : 4 ≤ L) : moment1 L ≤ (7/6:ℝ)*2^L/((L-2:ℕ):ℝ) := by
  have hl : 0 < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0<L-2 by omega)
  have h := wf_geometric_sum hL (by norm_num : (1:ℝ)<2)
  unfold moment1 weight
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => wf L (i+1)*(2:ℝ)^(i+1))]
  apply div_le_div_of_nonneg_right _ hl.le
  have hp (b : ℝ) : b^L = b^(L-1)*b := by
    rw [← pow_succ, show L-1+1=L by omega]
  rw [hp] at h ⊢
  linarith

theorem moment2_le {L : ℕ} (hL : 4 ≤ L) : moment2 L ≤ (7/12:ℝ)*4^L/((L-2:ℕ):ℝ) := by
  have hl : 0 < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0<L-2 by omega)
  have h := wf_geometric_sum hL (by norm_num : (1:ℝ)<4)
  have hpow (k : ℕ) : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    rw [← pow_mul, mul_comm k, pow_mul]
    norm_num
  unfold moment2 weight
  simp_rw [hpow, div_mul_eq_mul_div, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => wf L (i+1)*(4:ℝ)^(i+1))]
  apply div_le_div_of_nonneg_right _ hl.le
  have hp (b : ℝ) : b^L = b^(L-1)*b := by
    rw [← pow_succ, show L-1+1=L by omega]
  rw [hp] at h ⊢
  linarith
end GBLinnikMajor
#print axioms GBLinnikMajor.moment1_le
#print axioms GBLinnikMajor.moment2_le
