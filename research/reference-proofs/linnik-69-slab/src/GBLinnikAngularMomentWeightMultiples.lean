import GBLinnikAngularMomentDivisorScaled
open Finset
namespace GBLinnikAngularMomentHistogram

def weightMultiple (qs : Finset ℕ) (Q M m : ℕ) : ℤ :=
  if m=0 then 0 else
    ∑ k ∈ Icc 1 (Q/m), if m*k∈qs then phiWeight M (m*k)*(m:ℤ)*ArithmeticFunction.moebius k else 0

theorem weightMultiple_eq (qs : Finset ℕ) (Q M m : ℕ)
    (hs : ∀ q ∈ qs, 0<q ∧ q≤Q) :
    weightMultiple qs Q M m = divisorWeight qs (phiWeight M) m := by
  unfold weightMultiple divisorWeight
  by_cases hm : m=0
  · simp [hm]
  · have hmp : 0<m := Nat.pos_of_ne_zero hm
    simp only [if_neg hm, hmp,and_true]
    rw [←sum_filter,←sum_filter]
    symm
    apply sum_bij (fun q _ => q/m)
    · intro q hq
      obtain ⟨hq,hd⟩ := mem_filter.mp hq
      have he := Nat.mul_div_cancel' hd
      apply mem_filter.mpr
      constructor
      · apply mem_Icc.mpr
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (hs q hq).1 hd) hmp
        · exact Nat.div_le_div_right (hs q hq).2
      · rwa [he]
    · intro a ha b hb h
      have e₁ := Nat.mul_div_cancel' (mem_filter.mp ha).2
      have e₂ := Nat.mul_div_cancel' (mem_filter.mp hb).2
      rw [h,e₂] at e₁
      exact e₁.symm
    · intro k hk
      obtain ⟨_,hq⟩ := mem_filter.mp hk
      exact ⟨m*k,mem_filter.mpr ⟨hq,dvd_mul_right _ _⟩,
        by rw [Nat.mul_div_cancel_left _ hmp]⟩
    · intro q hq
      rw [Nat.mul_div_cancel' (mem_filter.mp hq).2]

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.weightMultiple_eq
