import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card

-- child 1 zh: 当可容许三元组 H 含 3 的倍数时，存在任意大的平移 n，使 n+a 与 n+b 同为素数，其中 a < b 取自 H。
-- child 1 en: When the admissible triple H contains a multiple of 3, there are arbitrarily large shifts n making n+a and n+b both prime for some a < b drawn from H.
-- child 2 zh: 当可容许三元组 H 不含 3 的倍数时，同一结论仍然成立。
-- child 2 en: When the admissible triple H contains no multiple of 3, the same conclusion still holds.

theorem Conjectures.Cuts.Cut5f39c1c67ad6052ab97650b0
    (h₁ : ∀ H : Finset ℕ, H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      (∃ a ∈ H, 3 ∣ a) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b))
    (h₂ : ∀ H : Finset ℕ, H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      ¬(∃ a ∈ H, 3 ∣ a) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) :
    (∀ H : Finset ℕ, H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) := by
  intro H hcard hadm B
  by_cases h3 : ∃ a ∈ H, 3 ∣ a
  · exact h₁ H hcard hadm h3 B
  · exact h₂ H hcard hadm h3 B
