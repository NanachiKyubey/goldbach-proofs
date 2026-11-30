import Mathlib

namespace Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f_aux

/-- `42 ^ 2 + 1 = 1765 = 5 * 353`. -/
theorem dvd : (353 : ℕ) ∣ (42 : ℕ) ^ (2 : ℕ) + (1 : ℕ) := by
  norm_num

theorem prime : Nat.Prime 353 := by
  norm_num

/-- `21 ^ 13231 < 353 ^ 10000`, because `21 ^ 3 ≤ 353 ^ 2`, `13231 = 1 + 3 * 4410`,
`8821 = 1 + 2 * 4410` and `8821 < 10000`. -/
theorem pow_lt : (21 : ℕ) ^ (13231 : ℕ) < (353 : ℕ) ^ (10000 : ℕ) := by
  have h2 : (21 : ℕ) ^ 3 ≤ (353 : ℕ) ^ 2 := by norm_num
  have h3 : (21 : ℕ) ≤ 353 := by norm_num
  have h4 : ((21 : ℕ) ^ 3) ^ 4410 ≤ ((353 : ℕ) ^ 2) ^ 4410 :=
    Nat.pow_le_pow_left h2 4410
  have e1 : (21 : ℕ) ^ (13231 : ℕ) = 21 * ((21 : ℕ) ^ 3) ^ 4410 := by
    rw [show (13231 : ℕ) = 1 + 3 * 4410 by norm_num, pow_add, pow_one, pow_mul]
  have e2 : (353 : ℕ) * ((353 : ℕ) ^ 2) ^ 4410 = (353 : ℕ) ^ (8821 : ℕ) := by
    calc (353 : ℕ) * ((353 : ℕ) ^ 2) ^ 4410
        = (353 : ℕ) ^ 1 * ((353 : ℕ) ^ 2) ^ 4410 := by rw [pow_one]
      _ = (353 : ℕ) ^ (1 + 2 * 4410) := by rw [pow_add, pow_mul]
      _ = (353 : ℕ) ^ (8821 : ℕ) := by norm_num
  calc (21 : ℕ) ^ (13231 : ℕ)
      = 21 * ((21 : ℕ) ^ 3) ^ 4410 := e1
    _ ≤ 353 * ((353 : ℕ) ^ 2) ^ 4410 := Nat.mul_le_mul h3 h4
    _ = (353 : ℕ) ^ (8821 : ℕ) := e2
    _ < (353 : ℕ) ^ (10000 : ℕ) :=
        Nat.pow_lt_pow_right (by decide) (by norm_num)

end Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f_aux

/-- Small range: for every bound `x1 ≤ 20` the single witness `x3 = 21`, `x4 = 42`, `x5 = 353`
works: `21 ≤ 42 ≤ 2 * 21`, `353` is prime, `353 ∣ 42 ^ 2 + 1` and `21 ^ 13231 < 353 ^ 10000`. -/
theorem Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f :
    ∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ) (x5 : ℕ), x1 < x3 ∧ x3 ≤ x4 ∧ x4 ≤ (2 : ℕ) * x3 ∧
      Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (13231 : ℕ) < x5 ^ (10000 : ℕ) := by
  intro x1 hx1
  refine ⟨21, 42, 353, ?_, ?_, ?_,
    Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f_aux.prime,
    Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f_aux.dvd,
    Conjectures.Cuts.Task1808b5bd7c3adae9f001d34f_aux.pow_lt⟩
  · omega
  · omega
  · omega
