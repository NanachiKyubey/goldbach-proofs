import GBLinnikDirectionMomentLink
open Finset
noncomputable section
namespace GBLinnikDir14
open GBLinnikWeights

theorem cosine_square_coboundary (c : ℝ) :
    -c = 1/2 + ((2*c^2-1)-c)/3-(2/3)*(c+1/2)^2 := by ring

theorem coerce_sum_weights (K : ℕ) (hK : 5≤K) (f : ℕ→ℝ) :
    ∑ i ∈ range K, wf K (i+1)*f i =
      (∑ i ∈ range K, f i) - (2/3)*(f 0+f (K-1)) - (1/3)*(f 1+f (K-2)) := by
  have hi (i : ℕ) (hi : i ∈ range K) : wf K (i+1)*f i =
      f i - (if i=0 then (2/3)*f i else 0) - (if i=K-1 then (2/3)*f i else 0) -
      (if i=1 then (1/3)*f i else 0) - (if i=K-2 then (1/3)*f i else 0) := by
    have h := mem_range.mp hi
    unfold wf
    split_ifs <;> first | (ring; done) | omega
  rw [sum_congr rfl hi]
  simp only [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr (by omega : 0<K)),
    ite_eq_left (mem_range.mpr (by omega : 1<K)),
    ite_eq_left (mem_range.mpr (by omega : K-1<K)),
    ite_eq_left (mem_range.mpr (by omega : K-2<K))]
  ring

theorem telescope (f : ℕ→ℝ) (K : ℕ) :
    ∑ i ∈ range K, (f (i+1)-f i) = f K-f 0 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ,ih]; ring

theorem edge_term (f : ℕ→ℝ) (K : ℕ) (hK : 5≤K) :
    (∑ i ∈ range K, wf K (i+1)*(f (i+1)-f i))/3 =
      (f (K-2)+f (K-1)+f K-f 0-f 1-f 2)/9 := by
  rw [coerce_sum_weights K hK,telescope]
  rw [show K-1+1=K by omega,show K-2+1=K-1 by omega]
  norm_num
  ring

theorem weights_total (K : ℕ) (hK : 5≤K) :
    ∑ i ∈ range K, wf K (i+1) = ((K-2:ℕ):ℝ) := by
  have h := coerce_sum_weights K hK (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h
  rw [h,Nat.cast_sub (by omega : 2≤K)]
  ring

theorem negative_cos_fejer (K : ℕ) (hK : 5≤K) (f : ℕ→ℝ)
    (hstep : ∀ i, f (i+1)=2*(f i)^2-1) :
    ∑ i ∈ range K, wf K (i+1)*(-f i) =
      (((K-2:ℕ):ℝ)/2) -
      (2/3)*(∑ i ∈ range K, wf K (i+1)*(f i+1/2)^2) +
      (f (K-2)+f (K-1)+f K-f 0-f 1-f 2)/9 := by
  have hpoint (i : ℕ) (hi : i∈range K) :
      wf K (i+1)*(-f i) = (1/2)*wf K (i+1) -
        (2/3)*(wf K (i+1)*(f i+1/2)^2) + (1/3)*(wf K (i+1)*(f (i+1)-f i)) := by
    rw [hstep i]
    ring
  rw [sum_congr rfl hpoint,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
    weights_total K hK,←edge_term f K hK]
  ring

theorem actual_cos_doubling (s : ℕ) (x : ℝ) :
    Real.cos (2*Real.pi*((2:ℝ)^(s+1)*x)) =
      2*Real.cos (2*Real.pi*((2:ℝ)^s*x))^2-1 := by
  rw [show 2*Real.pi*((2:ℝ)^(s+1)*x)=2*(2*Real.pi*((2:ℝ)^s*x)) by rw [pow_succ]; ring]
  exact Real.cos_two_mul _

#print axioms negative_cos_fejer
end GBLinnikDir14
