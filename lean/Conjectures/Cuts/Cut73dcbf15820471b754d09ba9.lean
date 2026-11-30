import Mathlib

-- child 1 zh: H 含 0 时：存在 n > B 与 a < b ∈ H 使 n+a、n+b 同为素数。
-- child 1 en: When 0 belongs to H: for every B there are n > B and a < b in H with n+a, n+b both prime.
-- child 2 zh: H 不含 0 时：存在 n > B 与 a < b ∈ H 使 n+a、n+b 同为素数。
-- child 2 en: When 0 does not belong to H: for every B there are n > B and a < b in H with n+a, n+b both prime.

theorem Conjectures.Cuts.Cut73dcbf15820471b754d09ba9
    (h₁ : ∀ (H : Finset ℕ), H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      (0 : ℕ) ∈ H →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n+a) ∧ Nat.Prime (n+b))
    (h₂ : ∀ (H : Finset ℕ), H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      (0 : ℕ) ∉ H →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n+a) ∧ Nat.Prime (n+b)) :
    (∀ H : Finset ℕ, H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n+a) ∧ Nat.Prime (n+b)) := by
  intro H hcard hadm B
  by_cases h : (0 : ℕ) ∈ H
  · exact h₁ H hcard hadm h B
  · exact h₂ H hcard hadm h B
