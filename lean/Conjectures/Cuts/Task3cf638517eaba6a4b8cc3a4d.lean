import Mathlib

namespace Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d_aux

/-- `26 ^ 2 + 1 = 677`, and `677` is prime, so `677 ∣ 26 ^ 2 + 1`. -/
theorem dvd : (677 : ℕ) ∣ 26 ^ (2 : ℕ) + (1 : ℕ) := by
  norm_num

theorem prime : Nat.Prime 677 := by
  norm_num

/-- `26 ^ 1323 < 677 ^ 1000`, because `26 ^ 3 < 677 ^ 2`, `1323 = 3 * 441`, `882 = 2 * 441`
and `882 ≤ 1000`. -/
theorem pow_lt : (26 : ℕ) ^ (1323 : ℕ) < 677 ^ (1000 : ℕ) := by
  have h3 : (26 : ℕ) ^ 3 < 677 ^ 2 := by norm_num
  have hp : ((26 : ℕ) ^ 3) ^ 441 < (677 ^ 2) ^ 441 :=
    Nat.pow_lt_pow_left h3 (by norm_num)
  have e1 : (26 : ℕ) ^ 1323 = ((26 : ℕ) ^ 3) ^ 441 := by
    rw [show (1323 : ℕ) = 3 * 441 by norm_num, pow_mul]
  have e2 : (677 : ℕ) ^ 882 = (677 ^ 2) ^ 441 := by
    rw [show (882 : ℕ) = 2 * 441 by norm_num, pow_mul]
  have hle : (677 : ℕ) ^ 882 ≤ 677 ^ 1000 :=
    Nat.pow_le_pow_right (by decide) (by norm_num)
  calc (26 : ℕ) ^ 1323 = ((26 : ℕ) ^ 3) ^ 441 := e1
    _ < (677 ^ 2) ^ 441 := hp
    _ = (677 : ℕ) ^ 882 := e2.symm
    _ ≤ 677 ^ 1000 := hle

end Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d_aux

/-- Small range: for every bound `x1 ≤ 20` the single witness `x3 = 26`, `x4 = 677` works,
since `26 ^ 2 + 1 = 677` is prime and `26 ^ 1323 < 677 ^ 1000`. -/
theorem Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d :
    ∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ) := by
  intro x1 hx1
  refine ⟨26, 677, ?_, Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d_aux.prime,
    Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d_aux.dvd,
    Conjectures.Cuts.Task3cf638517eaba6a4b8cc3a4d_aux.pow_lt⟩
  omega
