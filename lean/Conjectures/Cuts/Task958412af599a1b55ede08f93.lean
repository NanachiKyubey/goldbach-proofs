import Mathlib

/-!
# Premise 1/2 of the cut `L-goldbach-cut-c324835e7d094a04dcfb958b`

The statement introduces the seven local definitions `x1 … x7` and asks for

  `x7 x8 x9 ^ 2 ≤ (x1 (log 2 (x8 + 2)) x9 - (x4 x8 x9 : ℝ) / x6 x8) ^ 2`

for all `x8 x9 : ℕ`, where `x7 n m = max 0 (x1 (log 2 (n + 2)) m - (x4 n m : ℝ) / x6 n)`.

Writing `A` for the bracketed expression, the claim is `(max 0 A) ^ 2 ≤ A ^ 2`, which
holds for every real `A`: if `0 ≤ A` the two sides are equal, and if `A < 0` the left
hand side is `0 ≤ A ^ 2`.  No property of the sieve product, of the almost-prime
counting functions or of the divisor sum `x6` is needed; the `have`/`let` bindings only
fix the meaning of `A`.  In particular the statement is proved as quantified over all
`x8 x9 : ℕ`, with no restriction on the range.
-/

theorem Conjectures.Cuts.Task958412af599a1b55ede08f93 :
    have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - ↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card / ↑x3) / ((1 : ℝ) - (1 : ℝ) / ↑x3) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + ↑(x3 x6).card) / (↑x6 + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - ↑(x4 x7 x8) / x6 x7); ∀ (x8 x9 : ℕ), x7 x8 x9 ^ (2 : ℕ) ≤ (x1 (Nat.log (2 : ℕ) (x8 + (2 : ℕ))) x9 - ↑(x4 x8 x9) / x6 x8) ^ (2 : ℕ) := by
  have key : ∀ A : ℝ, Max.max (0 : ℝ) A ^ (2 : ℕ) ≤ A ^ (2 : ℕ) := by
    intro A
    rcases le_total (0 : ℝ) A with hA | hA
    · rw [max_eq_right hA]
    · rw [max_eq_left hA]
      nlinarith [sq_nonneg A]
  dsimp only
  exact fun x8 x9 => key _
