import Mathlib

open Finset

/- child 1 zh: 情形一：每个 D* 中的目标都有一对素数表示。
   child 1 en: Case one: every target in D* admits a pair of prime summands.
   child 2 zh: 情形二：每个 D* 中的目标都有两个 n=p+rv 的表示，其中 r<v 为素数，r 不整除 n 且 r 三次方大于 n。
   child 2 en: Case two: every target in D* admits two representations n=p+rv with primes r<v, r not dividing n and r cubed above n.
   Source: the disjunction split follows the two cases of the finite range coverage route in goldbach-proofs (the D* coverage tasks FR-9015 and FR-9018). -/

theorem Conjectures.Cuts.Cutc5813bd7ec11a71d9af84802
    (hA : ∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1)
    (hB : ∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x1) :
    (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) := by
  intro x1 hbig hdiv hsmall
  exact Or.inl (hA x1 hbig hdiv hsmall)
