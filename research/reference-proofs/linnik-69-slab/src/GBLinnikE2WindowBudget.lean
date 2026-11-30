import GBLinnikE2MassCertified
import Mathlib.Analysis.SpecificLimits.Basic

open Real Finset
noncomputable section
namespace GBLinnikE2WindowBudget
open GBLinnikE2Mass GBLinnikE2MassCertified

def weight (b : ℝ) (n : ℕ) : ℝ :=
  exp (b-((n:ℝ)+1))/mass (exp (b-((n:ℝ)+1)))

def denom (n : ℕ) : ℝ := if n=0 then 0.68 else if n=1 then 0.44 else 0.18

lemma denom_pos (n : ℕ) : 0<denom n := by unfold denom; split_ifs <;> norm_num

lemma exp_start {b : ℝ} (n : ℕ) :
    exp (b-((n:ℝ)+1)) = exp b*(exp 1)⁻¹^(n+1) := by
  rw [Real.exp_sub, div_eq_mul_inv, inv_pow, ← Real.exp_nat_mul]
  push_cast
  ring

lemma mass_at_start {b : ℝ} (hb : 60≤exp b) (n : ℕ) (hv : 1≤ b-((n:ℝ)+1)) :
    denom n ≤ mass (exp (b-((n:ℝ)+1))) := by
  have he := GBLinnikE2Scalar.e1_bounds.2
  unfold GBLinnikE2Scalar.e1 at he
  unfold denom
  split_ifs with h0 h1
  · subst n
    apply mass_ge_large
    simp only [Nat.cast_zero,zero_add,Real.exp_sub]
    apply (le_div_iff₀ (Real.exp_pos _)).2
    linarith
  · subst n
    apply mass_ge_medium
    norm_num only [Nat.cast_one,Real.exp_sub]
    rw [show (2:ℝ) = (2:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    apply (le_div_iff₀ (by positivity)).2
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le he 2
    linarith [show (8:ℝ)*2.719^2≤60 by norm_num]
  · exact mass_ge_small (Real.exp_le_exp.mpr hv)

lemma weight_le {b : ℝ} (hb : 60≤exp b) (n : ℕ) (hv : 1≤ b-((n:ℝ)+1)) :
    weight b n ≤ exp b*((3/8:ℝ)^(n+1)/denom n) := by
  have hm := mass_at_start hb n hv
  have hm' := (denom_pos n).trans_le hm
  have he := GBLinnikE2Scalar.e1_bounds.1
  unfold GBLinnikE2Scalar.e1 at he
  have hi : (exp 1)⁻¹ ≤ (3/8:ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (exp 1)⁻¹) hi (n+1)
  unfold weight
  calc
    _ ≤ exp (b-((n:ℝ)+1))/denom n := div_le_div_of_nonneg_left (by positivity) (denom_pos n) hm
    _ ≤ (exp b*(3/8:ℝ)^(n+1))/denom n := by
      rw [exp_start]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
        (denom_pos n).le
    _ = _ := by ring

lemma tail_bound (n : ℕ) :
    (∑ i ∈ Finset.range n,(3/8:ℝ)^(i+3)/0.18) ≤ ((3/8:ℝ)^3/0.18)*(8/5) := by
  have h := hasSum_geometric_of_lt_one (r := (3/8:ℝ)) (by norm_num) (by norm_num)
  have hsum : (∑ i ∈ Finset.range n,(3/8:ℝ)^i) ≤ 8/5 := by
    have hl := h.summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
    rw [h.tsum_eq] at hl
    norm_num at hl ⊢
    exact hl
  calc
    _ = ((3/8:ℝ)^3/0.18) * ∑ i ∈ Finset.range n,(3/8:ℝ)^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

lemma series_bound (n : ℕ) :
    (∑ i ∈ Finset.range n,(3/8:ℝ)^(i+1)/denom i) ≤ 1.34 := by
  match n with
  | 0 => norm_num
  | 1 => norm_num [denom,Finset.sum_range_succ]
  | n+2 =>
    have hN : n+2 = 2+n := by omega
    rw [hN,Finset.sum_range_add]
    have htail :
        (∑ i ∈ Finset.range n,(3/8:ℝ)^(2+i+1)/denom (2+i)) ≤
          ((3/8:ℝ)^3/0.18)*(8/5) := by
      apply le_trans (le_of_eq ?_) (tail_bound n)
      apply Finset.sum_congr rfl
      intro i hiMem
      have hi : 2+i ≠ 0 := by omega
      have hi' : 2+i ≠ 1 := by omega
      simp only [denom,hi,hi',ite_false]
      rw [show 2+i+1=i+3 by omega]
    norm_num [denom,Finset.sum_range_succ] at *
    linarith

theorem complete_windows {b : ℝ} (n : ℕ) (hb : 60≤exp b) (hv : 1≤b-(n:ℝ)) :
    (∑ i ∈ Finset.range n,weight b i) ≤ 1.34*exp b := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, exp b*((3/8:ℝ)^(i+1)/denom i) := by
      apply Finset.sum_le_sum
      intro i hi
      apply weight_le hb i
      have hn : ((i:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (1.34:ℝ)]
      exact mul_le_mul_of_nonneg_left (series_bound n) (Real.exp_pos _).le

/-- Scalar charge for all complete backward windows plus one [1,2]
remainder, under the audited bound for one window. -/
theorem total_windows {b U : ℝ} (n : ℕ)
    (hb : 60≤exp b) (hv : 1≤b-(n:ℝ)) (hU : 60≤U) (hex : exp b≤1.01*U) :
    14*((∑ i ∈ Finset.range n, weight b i)+exp 1/mass (exp 1)) ≤ 22.5*U := by
  have hC := complete_windows n hb hv
  have hsmall := mass_ge_small (T := exp 1) le_rfl
  have he := GBLinnikE2Scalar.e1_bounds.2
  unfold GBLinnikE2Scalar.e1 at he
  have hu : exp 1/mass (exp 1) ≤ 2.719/0.18 :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num : 0 < (0.18:ℝ)) hsmall).trans
      (div_le_div_of_nonneg_right he (by norm_num))
  have hconst : (14:ℝ)*(2.719/0.18) ≤ (22.5-14*1.34*1.01)*60 := by norm_num
  linarith only [hC, hu, hex, hconst, hU]

lemma unit_factor : exp 1 * (√(21/20:ℝ) +
    2*(1-exp (-(1:ℝ)/2))*√((3/4)*exp 1))^2 ≤ 14 := by
  have he := GBLinnikE2Scalar.e1_bounds.2
  unfold GBLinnikE2Scalar.e1 at he
  have hC := GBLinnikE2Scalar.coefficient_bound
  unfold GBLinnikE2Scalar.e1 at hC
  rw [neg_div, Real.exp_neg, Real.exp_half]
  have h₁ : √(21/20:ℝ) ≤ 1.025 := (Real.sqrt_le_iff).2 (by norm_num)
  have h₂ : √((3/4)*exp 1) ≤ 1.429 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by linarith⟩
  calc
    _ ≤ (2.719:ℝ)*(1.025+0.788*1.429)^2 := by
      have := hC.1
      have := hC.2
      gcongr
    _ ≤ _ := by norm_num

lemma principal_offset {L c : ℝ} (hL : 6 ≤ L) (hc : c ≤ 32/15) :
    L+c ≤ (61/45)*L := by linarith

lemma normalized_tail_prefactor :
    (21/10:ℝ)*22.5*(61/45)^2*(1.076/(2*Real.pi)) ≤ 15 := by
  have hp : 3.14 ≤ Real.pi := Real.pi_gt_d2.le
  have h : (1.076:ℝ)/(2*Real.pi) ≤ 1.076/6.28 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

#print axioms unit_factor
#print axioms normalized_tail_prefactor
#print axioms total_windows
end GBLinnikE2WindowBudget
