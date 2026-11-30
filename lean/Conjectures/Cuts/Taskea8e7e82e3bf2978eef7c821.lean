import Mathlib

namespace Conjectures.Cuts

/-- Premise 1/2 of a cut of `L-joshi-abc-cut-1042cf0a17d3aa3c18a486b6`: for a squarefree
natural number `x1`, the product of the prime factors of `x1 - 1` times the product of the
prime factors of `x1` is at least `x1`.  The second factor equals `x1` because `x1` is
squarefree, and the first factor is a nonempty-free product of primes, hence at least `1`. -/
theorem Taskea8e7e82e3bf2978eef7c821 :
    ∀ (x1 : ℕ), Squarefree x1 →
      x1 ≤ (x1 - (1 : ℕ)).primeFactors.prod id * x1.primeFactors.prod id := by
  intro x1 h
  have hr : x1.primeFactors.prod id = x1 := by
    simpa using Nat.prod_primeFactors_of_squarefree h
  have h1 : 1 ≤ (x1 - (1 : ℕ)).primeFactors.prod id := by
    apply Finset.one_le_prod
    intro p hp
    exact Nat.le_of_lt (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp))
  rw [hr]
  calc x1 = 1 * x1 := (one_mul x1).symm
    _ ≤ (x1 - (1 : ℕ)).primeFactors.prod id * x1 := Nat.mul_le_mul_right x1 h1

end Conjectures.Cuts
