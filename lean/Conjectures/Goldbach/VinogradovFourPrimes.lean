import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes

/-!
# Four-prime corollaries of Vinogradov's theorem

The verified theorem `Conjectures.Goldbach.VinogradovThreePrimes` states that every
sufficiently large odd number is a sum of three primes.  Adding the prime `3` to an
odd number gives an even number, so every sufficiently large even number is a sum of
four primes and every sufficiently large integer is a sum of at most four primes.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace VinogradovFourPrimes

/-- Every sufficiently large even number is a sum of four primes. -/
theorem four_primes_even : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∃ p q r s : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime s ∧ p + q + r + s = n := by
  obtain ⟨N₀, hV⟩ := VinogradovThreePrimes
  refine ⟨N₀ + 3, ?_⟩
  intro n hn heven
  have hodd : Odd (n - 3) := by
    obtain ⟨k, rfl⟩ := heven
    exact ⟨k - 2, by omega⟩
  have hle : N₀ ≤ n - 3 := by omega
  obtain ⟨p, q, r, hp, hq, hr, hpqr⟩ := hV (n - 3) hle hodd
  refine ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, ?_⟩
  omega

/-- Every sufficiently large integer is a sum of at most four primes. -/
theorem at_most_four_primes : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ k : ℕ, k ≤ 4 ∧ ∃ a : Fin k → ℕ, (∀ i, Nat.Prime (a i)) ∧ n = ∑ i, a i := by
  obtain ⟨N₀, hV⟩ := VinogradovThreePrimes
  obtain ⟨N₁, hF⟩ := four_primes_even
  refine ⟨max (N₀ + 3) N₁, ?_⟩
  intro n hn
  by_cases heven : Even n
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, hsum⟩ := hF n (by omega) heven
    refine ⟨4, by omega, ![p, q, r, s], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hp, hq, hr, hs]
    · rw [Fin.sum_univ_four]
      simpa using hsum.symm
  · have hodd : Odd n := by
      rcases Nat.even_or_odd n with h | h
      · exact absurd h heven
      · exact h
    obtain ⟨p, q, r, hp, hq, hr, hpqr⟩ := hV n (by omega) hodd
    refine ⟨3, by omega, ![p, q, r], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hp, hq, hr]
    · rw [Fin.sum_univ_three]
      simpa using hpqr.symm

end VinogradovFourPrimes
end Conjectures.Goldbach
