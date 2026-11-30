import GBLinnikAngularMomentCompactCharge
open Finset
namespace GBLinnikAngularMomentHistogram

def divisorWeight (qs : Finset ℕ) (W : ℕ→ℤ) (m : ℕ) : ℤ :=
  ∑ q ∈ qs, if m∣q ∧ 0<m then W q*(m:ℤ)*ArithmeticFunction.moebius (q/m) else 0

theorem weighted_divisor_swap (qs : Finset ℕ) (Q : ℕ)
    (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q) (W C : ℕ→ℤ) :
    ∑ q ∈ qs, W q * (∑ m ∈ q.divisors, (m:ℤ)*ArithmeticFunction.moebius (q/m)*C m) =
      ∑ m ∈ range (Q+1), divisorWeight qs W m * C m := by
  have hh (q : ℕ) (hq : q ∈ qs) :
      (∑ m ∈ q.divisors, W q*((m:ℤ)*ArithmeticFunction.moebius (q/m)*C m)) =
      ∑ m ∈ range (Q+1), if m∣q ∧ 0<m then W q*(m:ℤ)*ArithmeticFunction.moebius (q/m)*C m else 0 := by
    have hs : q.divisors = ((range (Q+1)).filter (fun m => m∣q ∧ 0<m)) := by
      ext m
      rw [Nat.mem_divisors,mem_filter,mem_range]
      have hq' := hqs q hq
      constructor
      · rintro ⟨hm,h0⟩
        exact ⟨by have := Nat.le_of_dvd hq'.1 hm; omega,hm,Nat.pos_of_dvd_of_pos hm hq'.1⟩
      · rintro ⟨_,hm,hp⟩
        exact ⟨hm,hq'.1.ne'⟩
    rw [hs,sum_filter]
    apply sum_congr rfl
    intro m hm
    split_ifs <;> ring
  calc
    _ = ∑ q ∈ qs, ∑ m ∈ range (Q+1), (if m∣q ∧ 0<m then
        W q*(m:ℤ)*ArithmeticFunction.moebius (q/m)*C m else 0) := by
      apply sum_congr rfl
      intro q hq
      rw [mul_sum,hh q hq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      unfold divisorWeight
      rw [sum_mul]
      apply sum_congr rfl
      intro q hq
      split_ifs <;> ring

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.weighted_divisor_swap
