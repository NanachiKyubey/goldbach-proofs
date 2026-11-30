import GBLinnikMajorAnalyticCompactMersenneEuler

open Finset Nat ArithmeticFunction
open scoped zeta
namespace GBLinnikMajorAnalyticCompactGeometryPull

noncomputable section

def scoreAF (h : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n=0 then 0 else ∏ p∈n.primeFactors,primeRamCoeff h p
  map_zero' := by simp

lemma scoreAF_apply {n : ℕ} (hn : n≠0) (h : ℕ) :
    scoreAF h n=∏ p∈n.primeFactors,primeRamCoeff h p := by
  change (if n=0 then 0 else _) = _
  rw [if_neg hn]

lemma scoreAF_mult (h : ℕ) : IsMultiplicative (scoreAF h) := by
  constructor
  · rw [scoreAF_apply one_ne_zero,primeFactors_one,prod_empty]
  · intro m n hm
    by_cases hm0 : m=0
    · subst m; simp [scoreAF]
    by_cases hn0 : n=0
    · subst n; simp [scoreAF]
    rw [scoreAF_apply (Nat.mul_ne_zero hm0 hn0),scoreAF_apply hm0,scoreAF_apply hn0,
      primeFactors_mul hm0 hn0,Finset.prod_union hm.disjoint_primeFactors]

/-- The exact signed Euler product for every finite set of odd primes,
without a GRH or a precomputed singular-series constant. -/
theorem ramScore_finite_product {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) (h : ℕ) :
    (∑ q ∈ (∏p∈P,p).divisors,ramScore q h)=∏ p ∈ P,(1+primeRamCoeff h p) := by
  let M := ∏ p∈P,p
  have hM : Squarefree M := by
    unfold M
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((hP a ha).coprime_iff_not_dvd.mpr
        (fun h => hab ((Nat.prime_dvd_prime_iff_eq (hP a ha) (hP b hb)).mp h)))
    · exact fun p hp => (hP p hp).squarefree
  have hPf : M.primeFactors=P := Nat.primeFactors_prod hP
  have he := IsMultiplicative.prodPrimeFactors_add_of_squarefree isMultiplicative_zeta.natCast
    (scoreAF_mult h) hM
  rw [ArithmeticFunction.prodPrimeFactors_apply hM.ne_zero,coe_zeta_mul_apply,hPf] at he
  have hpVal (p : ℕ) (hp : p∈P) : (↑ζ+scoreAF h) p = 1+primeRamCoeff h p := by
    rw [ArithmeticFunction.add_apply]
    rw [ArithmeticFunction.natCoe_apply,zeta_apply_ne (hP p hp).ne_zero,Nat.cast_one,
      scoreAF_apply (hP p hp).ne_zero,(hP p hp).primeFactors,prod_singleton]
  change (∑ q ∈ M.divisors,ramScore q h)=_
  rw [←Finset.prod_congr rfl hpVal,he]
  apply Finset.sum_congr rfl
  intro q hq
  have hqD := Nat.dvd_of_mem_divisors hq
  have hqSq : Squarefree q := hM.squarefree_of_dvd hqD
  rw [ramScore_squarefree hqSq,scoreAF_apply hqSq.ne_zero]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ramScore_finite_product
