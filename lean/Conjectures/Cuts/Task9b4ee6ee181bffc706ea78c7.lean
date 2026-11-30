import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Since 6t + 3 = 3 (2t + 1), the number of prime factors of 6t + 3 is one more than that of
2t + 1. So it is at most 2 iff 2t + 1 has at most one prime factor, i.e. (as 2t + 1 ≥ 3) iff
2t + 1 is prime. -/

theorem Conjectures.Cuts.Task9b4ee6ee181bffc706ea78c7 : (∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → (Nat.Prime ((6 : ℕ) * x1 + (1 : ℕ)) ∧ ((6 : ℕ) * x1 + (1 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ↔ Nat.Prime ((6 : ℕ) * x1 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x1 + (1 : ℕ)))) := by
  intro t ht
  have h3 : 6 * t + 1 + 2 = 3 * (2 * t + 1) := by ring
  rw [h3]
  have hlen : (3 * (2 * t + 1)).primeFactorsList.length
      = 1 + (2 * t + 1).primeFactorsList.length := by
    rw [(Nat.perm_primeFactorsList_mul (by norm_num) (by omega)).length_eq, List.length_append,
      Nat.primeFactorsList_prime Nat.prime_three]
    rfl
  rw [hlen]
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨hp, ?_⟩
    have hne : (2 * t + 1).primeFactorsList ≠ [] := by
      rw [Ne, Nat.primeFactorsList_eq_nil]
      omega
    have hpos : 0 < (2 * t + 1).primeFactorsList.length := List.length_pos_of_ne_nil hne
    have h1 : ArithmeticFunction.cardFactors (2 * t + 1) = 1 := by
      rw [ArithmeticFunction.cardFactors_apply]
      omega
    exact ArithmeticFunction.cardFactors_eq_one_iff_prime.1 h1
  · rintro ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    rw [Nat.primeFactorsList_prime hq]
    simp
