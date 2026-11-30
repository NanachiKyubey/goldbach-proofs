import Mathlib

theorem Conjectures.Cuts.Task6470ba005f8399f7f8b40e27 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ),       x3 = (0 : ℕ) →         have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ↑((x5 ^ (2 : ℕ) + (1 : ℕ)).factorization x6) * Real.log ↑x6;         have x6 : ℕ → ℝ := fun (x6 : ℕ) => ∑ x7 ∈ Finset.Ioc x6 ((2 : ℕ) * x6), {x8 ∈ (x7 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x6 < x8 ∧ x8 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ)}.sum (x5 x7);         ∃ x7 > x3, x6 x7 ≤ ((1 : ℝ) - x1) * ↑x7 * Real.log ↑x7) := by
  intro x1 _ x3 hx3
  subst hx3
  dsimp only
  refine ⟨1, by omega, ?_⟩
  have hioc : Finset.Ioc 1 (2 * 1) = ({2} : Finset ℕ) := by decide
  have hempty : ({x8 ∈ (2 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | 1 < x8 ∧ x8 ^ (100000 : ℕ) ≤ 2 ^ (132301 : ℕ)} : Finset ℕ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rintro ⟨_, hpow⟩
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp5 : p ∣ 5 := by simpa using (Nat.mem_primeFactors.mp hp).2.1
    have heq : p = 5 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp hp5
    subst heq
    have hlt : 2 ^ (132301 : ℕ) < 5 ^ (100000 : ℕ) := by
      calc (2 : ℕ) ^ (132301 : ℕ)
          < 2 ^ (2 * 100000) := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (2 ^ 2) ^ 100000 := by rw [Nat.pow_mul]
        _ < 5 ^ (100000 : ℕ) := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  rw [hioc, Finset.sum_singleton, hempty, Finset.sum_empty]
  simp
