import Mathlib

theorem Conjectures.Cuts.Task1975fda247b64978d51d30b9 : ((∀ (x1 : ℕ), Nat.Prime x1 → x1.primeFactorsList.length ≤ (2 : ℕ)) ∧ ∀ x1 < (30 : ℕ), x1 % (6 : ℕ) = (4 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x4 < (30 : ℕ) ∧ x5 < (30 : ℕ) ∧ (x4 * (x4 + (2 : ℕ)) * x5 * (x5 + (2 : ℕ))).Coprime (30 : ℕ) ∧ (x4 + x5) % (30 : ℕ) = x1) := by
  constructor
  · intro m hm
    rw [Nat.primeFactorsList_prime hm]
    simp
  · have hFin : ∀ r ∈ Finset.range 30, r % 6 = 4 →
        ∃ a ∈ Finset.range 30, ∃ b ∈ Finset.range 30,
          (a * (a + 2) * b * (b + 2)).Coprime 30 ∧ (a + b) % 30 = r := by
      decide
    intro r hr30 hr6
    obtain ⟨a, ha, b, hb, hcop, hsum⟩ := hFin r (Finset.mem_range.mpr hr30) hr6
    exact ⟨a, b, Finset.mem_range.mp ha, Finset.mem_range.mp hb, hcop, hsum⟩
