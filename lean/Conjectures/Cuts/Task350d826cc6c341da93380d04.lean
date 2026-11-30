import Mathlib

theorem Conjectures.Cuts.Task350d826cc6c341da93380d04 : (∀ (x1 x2 : ℕ), x1 < (91 : ℕ) → x2 < (91 : ℕ) → (x1 * (x1 + (2 : ℕ)) * x2 * (x2 + (2 : ℕ))).Coprime (91 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), x6 < (546 : ℕ) ∧ x7 < (546 : ℕ) ∧ (x6 * (x6 + (2 : ℕ)) * x7 * (x7 + (2 : ℕ))).Coprime (546 : ℕ) ∧ x6 % (91 : ℕ) = x1 ∧ x7 % (91 : ℕ) = x2 ∧ ∀ (x8 : ℕ), x8 % (6 : ℕ) = (4 : ℕ) ∧ (x1 + x2) % (91 : ℕ) = x8 % (91 : ℕ) → (x6 + x7) % (546 : ℕ) = x8 % (546 : ℕ)) := by
  intro a b ha hb hcop91
  let A : ℕ := (455 + 456 * a) % 546
  let B : ℕ := (455 + 456 * b) % 546
  have hA546 : A < 546 := by dsimp [A]; omega
  have hB546 : B < 546 := by dsimp [B]; omega
  have hA91 : A % 91 = a := by dsimp [A]; omega
  have hB91 : B % 91 = b := by dsimp [B]; omega
  have hA6 : A % 6 = 5 := by dsimp [A]; omega
  have hB6 : B % 6 = 5 := by dsimp [B]; omega
  have hcop6 : (A * (A + 2) * B * (B + 2)).Coprime 6 := by
    have hM6 : (A * (A + 2) * B * (B + 2)) % 6 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod (A * (A + 2)), Nat.mul_mod A, Nat.add_mod A, Nat.add_mod B, hA6, hB6]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hM6]
    decide
  have hcop91' : (A * (A + 2) * B * (B + 2)).Coprime 91 := by
    have hM91 : (A * (A + 2) * B * (B + 2)) % 91 = (a * (a + 2) * b * (b + 2)) % 91 := by
      conv_lhs => rw [Nat.mul_mod, Nat.mul_mod (A * (A + 2)), Nat.mul_mod A, Nat.add_mod A, Nat.add_mod B, hA91, hB91]
      conv_rhs => rw [Nat.mul_mod, Nat.mul_mod (a * (a + 2)), Nat.mul_mod a, Nat.add_mod a, Nat.add_mod b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hM91, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop91
  have hcop546 : (A * (A + 2) * B * (B + 2)).Coprime 546 := hcop6.mul_right hcop91'
  refine ⟨A, B, hA546, hB546, hcop546, hA91, hB91, ?_⟩
  intro n ⟨hn6, hsum91⟩
  have hAB6 : (A + B) % 6 = 4 := by omega
  have hAB91 : (A + B) % 91 = (a + b) % 91 := by omega
  omega
