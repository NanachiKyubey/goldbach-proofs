import GBLinnikMajorAnalyticCompactPhiNumeric

open Finset Nat ArithmeticFunction
open scoped zeta
namespace GBLinnikMajorAnalyticCompactSquaredEuler
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactPhiEuler (oddPrimesLE)
open GBLinnikMajorAnalyticCompactPhiNumeric (telescoping_sum)

noncomputable section

def sqInvPhi : ArithmeticFunction ℝ where
  toFun n := (invPhi n)^2
  map_zero' := by simp [invPhi_apply]

lemma sqInvPhi_mult : IsMultiplicative sqInvPhi := by
  constructor
  · simp [sqInvPhi, invPhi_apply]
  · intro a b h
    change (invPhi (a*b))^2=(invPhi a)^2*(invPhi b)^2
    rw [invPhi_mult.map_mul_of_coprime h,mul_pow]

def sqEuler (p : ℕ) : ℝ := 1+1/((p:ℝ)-1)^2

lemma divisors_exact {m : ℕ} (hm : Squarefree m) :
    (∑ n ∈ m.divisors,sqInvPhi n) = ∏ p ∈ m.primeFactors,sqEuler p := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
    (f:=(↑ζ : ArithmeticFunction ℝ)) (g:=sqInvPhi) isMultiplicative_zeta.natCast sqInvPhi_mult hm
  rw [ArithmeticFunction.prodPrimeFactors_apply hm.ne_zero,coe_zeta_mul_apply] at h
  rw [←h]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.add_apply,natCoe_apply,zeta_apply_ne hp'.ne_zero,Nat.cast_one]
  change 1+(invPhi p)^2=_
  rw [primeInvPhi hp']
  unfold sqEuler
  simp [one_div,inv_pow]

theorem squarefree_odd_prefix (B : ℕ) :
    (∑ q ∈ sqOdds B,sqInvPhi q) ≤ ∏ p ∈ oddPrimesLE B,sqEuler p := by
  let T := oddPrimesLE B
  let M := ∏ p ∈ T,p
  have hPrime (p : ℕ) (hp : p∈T) : p.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hSq : Squarefree M := by
    unfold M
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((hPrime p hp).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (hPrime p hp) (hPrime r hr)).1 hd)))
    · exact fun p hp => (hPrime p hp).squarefree
  have hF : M.primeFactors=T := Nat.primeFactors_prod hPrime
  change _ ≤ ∏ p ∈ T,sqEuler p
  rw [←hF,←divisors_exact hSq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq0,hqs⟩ := Finset.mem_filter.mp hq
    have hqo : Odd q := (Finset.mem_filter.mp hq0).2
    have hqb : q≤B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq0).1).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hSq.ne_zero⟩
    nth_rw 1 [←Nat.prod_primeFactors_of_squarefree hqs]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hpP,hpD,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hqs.ne_zero) hpD).trans hqb,hpP⟩,
      fun he => (Nat.not_even_iff_odd.mpr hqo) (even_iff_two_dvd.mpr (he ▸ hpD))⟩
  · intro q _ _
    change 0≤(invPhi q)^2
    positivity

end
end GBLinnikMajorAnalyticCompactSquaredEuler
#print axioms GBLinnikMajorAnalyticCompactSquaredEuler.squarefree_odd_prefix
