import Mathlib

namespace Conjectures.Cuts.Task9f44b0b99d2af6a2a69e4a3f_aux

/-- The product of the prime factors of any natural number is at least `1`: the prime-factor
set is a `Finset` of primes, and the product of a `Finset` of naturals each `≥ 1` is `≥ 1`
(the empty product is `1`). -/
lemma one_le_rad (n : ℕ) : 1 ≤ (Nat.primeFactors n).prod id := by
  refine Finset.one_le_prod (fun p hp => ?_)
  exact Nat.one_le_of_lt (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp))

/-- The triple radical appearing in the statement is at least `1`. -/
lemma one_le_triple (x2 : ℕ) :
    1 ≤ (Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id *
        ((1 : ℕ) + x2).primeFactors.prod id := by
  have h1 : 1 ≤ (Nat.primeFactors (1 : ℕ)).prod id := one_le_rad 1
  have h2 : 1 ≤ x2.primeFactors.prod id := one_le_rad x2
  have h3 : 1 ≤ ((1 : ℕ) + x2).primeFactors.prod id := one_le_rad ((1 : ℕ) + x2)
  calc (1 : ℕ) = 1 * 1 * 1 := by ring
    _ ≤ (Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id *
        ((1 : ℕ) + x2).primeFactors.prod id := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

end Conjectures.Cuts.Task9f44b0b99d2af6a2a69e4a3f_aux

/-- Premise 1/2 of a cut of L-joshi-abc-cut-1042cf0a17d3aa3c18a486b6.  The triple radical `R`
is a positive natural number, hence `R ^ 2 ≥ 1`, while the range restriction `x2 ≤ 100` gives
`1 + x2 ≤ 101`; so `x1 = 101` works, with the premise `R < 1 + x2` unused. -/
theorem Conjectures.Cuts.Task9f44b0b99d2af6a2a69e4a3f :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1 : ℕ) < x2 → x2 ≤ (100 : ℕ) → (Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id * ((1 : ℕ) + x2).primeFactors.prod id < (1 : ℕ) + x2 → ↑((1 : ℕ) + x2) ≤ x1 * ↑((Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id * ((1 : ℕ) + x2).primeFactors.prod id) ^ (2 : ℕ) := by
  refine ⟨(101 : ℝ), by norm_num, ?_⟩
  intro x2 _hx2 hx100 _hlt
  have hR := Conjectures.Cuts.Task9f44b0b99d2af6a2a69e4a3f_aux.one_le_triple x2
  have hx : (1 : ℕ) + x2 ≤ 101 := by omega
  have hRreal : (1 : ℝ) ≤
      (((Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id *
        ((1 : ℕ) + x2).primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hR
  have hsq : (1 : ℝ) ≤
      (((Nat.primeFactors (1 : ℕ)).prod id * x2.primeFactors.prod id *
        ((1 : ℕ) + x2).primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℕ) := by
    nlinarith
  have hxreal : (((1 : ℕ) + x2 : ℕ) : ℝ) ≤ (101 : ℝ) := by exact_mod_cast hx
  nlinarith

