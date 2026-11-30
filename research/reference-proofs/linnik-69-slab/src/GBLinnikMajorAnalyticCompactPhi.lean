import GBLinnikMajorAnalyticCompactModelEnergy
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient

open ArithmeticFunction Finset
open scoped zeta
namespace GBLinnikMajorAnalyticCompactPhi

noncomputable section

def invPhi : ArithmeticFunction ℝ where
  toFun n := (n.totient:ℝ)⁻¹
  map_zero' := by simp

lemma invPhi_apply (n : ℕ) : invPhi n=(n.totient:ℝ)⁻¹ := rfl

lemma invPhi_mult : IsMultiplicative invPhi := by
  constructor
  · simp [invPhi_apply]
  · intro a b h
    simp [invPhi_apply,Nat.totient_mul h,mul_comm]

lemma primeInvPhi {p : ℕ} (h : p.Prime) :
    invPhi p = ((p:ℝ)-1)⁻¹ := by
  rw [invPhi_apply,Nat.totient_prime h,Nat.cast_sub h.one_lt.le,Nat.cast_one]

/-- Exact finite divisor decomposition of n/φ(n) on squarefree n. -/
theorem squarefree_divisor {n : ℕ} (hn : Squarefree n) :
    (n:ℝ)*invPhi n = ∑ d ∈ n.divisors, invPhi d := by
  have hc := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
    (f:=(↑ζ : ArithmeticFunction ℝ)) (g:=invPhi) isMultiplicative_zeta.natCast invPhi_mult hn
  rw [ArithmeticFunction.prodPrimeFactors_apply hn.ne_zero] at hc
  have hm : (ζ*invPhi) n=∑ d∈n.divisors, invPhi d := by
    rw [coe_zeta_mul_apply]
  rw [hm] at hc
  apply Eq.trans ?_ hc
  have ht : 0<(n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn.ne_zero.bot_lt
  have hP : 0<∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    apply prod_pos
    intro p hp
    exact sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  have he : ((n.totient:ℝ)*(∏ p ∈ n.primeFactors, (p:ℝ))) =
      (n:ℝ)*(∏ p ∈ n.primeFactors, ((p:ℝ)-1)) := by
    have hx := congrArg (fun t : ℕ => (t:ℝ)) (Nat.totient_mul_prod_primeFactors n)
    push_cast at hx
    convert hx using 2
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
  have hEq : ∏ p ∈ n.primeFactors, ((↑ζ:ArithmeticFunction ℝ)+invPhi) p =
      (∏ p ∈ n.primeFactors, (p:ℝ))/(∏ p ∈ n.primeFactors, ((p:ℝ)-1)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.add_apply,primeInvPhi hh,natCoe_apply,zeta_apply_ne hh.ne_zero,Nat.cast_one]
    have hp1 : (1:ℝ)<p := by exact_mod_cast hh.one_lt
    field_simp
    <;> ring
  rw [hEq, invPhi_apply]
  field_simp
  linarith

end
end GBLinnikMajorAnalyticCompactPhi
#print axioms GBLinnikMajorAnalyticCompactPhi.squarefree_divisor
