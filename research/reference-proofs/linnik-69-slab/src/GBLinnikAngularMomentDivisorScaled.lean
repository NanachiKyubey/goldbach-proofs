import GBLinnikAngularMomentDivisorSwap
open Finset
namespace GBLinnikAngularMomentHistogram

def phiWeight (M q : ℕ) : ℤ := (M/q.totient^2 : ℕ)

theorem scale_swap (qs : Finset ℕ) (Q M D : ℕ)
    (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q) (hM : 0<M) (hD : 0<D)
    (hdiv : ∀ q ∈ qs, q.totient^2 ∣ M) (C : ℕ→ℤ) :
    ∑ q ∈ qs, ((∑ m ∈ q.divisors, (m:ℤ)*ArithmeticFunction.moebius (q/m)*C m:ℤ):ℚ) /
      ((D:ℚ)*(q.totient:ℚ)^2) =
      (∑ m ∈ range (Q+1), divisorWeight qs (phiWeight M) m * C m:ℤ)/((M:ℚ)*(D:ℚ)) := by
  rw [←weighted_divisor_swap qs Q hqs (phiWeight M) C]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro q hq
  have hphi : 0<q.totient := Nat.totient_pos.mpr (hqs q hq).1
  have hval : ((phiWeight M q:ℤ):ℚ)*(q.totient:ℚ)^2 = (M:ℚ) := by
    unfold phiWeight
    exact_mod_cast Nat.div_mul_cancel (hdiv q hq)
  field_simp
  linear_combination -hval *
    (∑ m ∈ q.divisors, (m:ℚ)*(ArithmeticFunction.moebius (q/m):ℤ)*(C m:ℚ))

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.scale_swap
