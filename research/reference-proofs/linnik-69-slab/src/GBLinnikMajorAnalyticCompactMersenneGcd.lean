import GBLinnikMajorAnalyticCompactMersennePartial
import Mathlib.NumberTheory.Primorial

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull

/-- A precomputed primorial and one integer gcd are enough to certify the
complete list of small prime factors of a Mersenne lag. -/
theorem smallRad_gcd {P h : ℕ} (hh : 0<h) :
    smallRad P h = Nat.gcd h (∏ p ∈ Nat.primesLE P,p) := by
  let M := ∏ p ∈ Nat.primesLE P,p
  have hs (p : ℕ) (hp : p∈Nat.primesLE P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hM : Squarefree M := by
    unfold M
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((hs a ha).coprime_iff_not_dvd.mpr
        (fun h => hab ((Nat.prime_dvd_prime_iff_eq (hs a ha) (hs b hb)).mp h)))
    · exact fun p hp => (hs p hp).squarefree
  have hg : Squarefree (Nat.gcd h M) := hM.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have hP : M.primeFactors=Nat.primesLE P := Nat.primeFactors_prod hs
  change smallRad P h=Nat.gcd h M
  rw [←Nat.prod_primeFactors_of_squarefree hg]
  have he : smallPrimes P h=(Nat.gcd h M).primeFactors := by
    rw [Nat.primeFactors_gcd hh.ne' hM.ne_zero,hP]
    ext p
    rw [smallPrime_mem hh.ne',mem_inter,Nat.mem_primeFactors,Nat.mem_primesLE]
    have hn : h≠0 := hh.ne'
    tauto
  unfold smallRad
  rw [he]

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.smallRad_gcd
