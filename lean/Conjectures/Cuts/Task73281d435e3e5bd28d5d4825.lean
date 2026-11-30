import Mathlib

/-!
# L-goldbach-cut-73281d435e3e5bd28d5d4825

Premise 1/2 of a cut of L-goldbach-cut-5a382c25337a231b4007bbb7
(representations route, program: correlation).

The exponent `x1` is forced to `0` by the hypothesis, so `Real.log ↑x4 ^ x1 = 1`
for every `x4` and the logarithm never matters (in particular nothing has to be
said about `Real.log` at `0` or `1`).  What remains is the counting inequality
`#S ≤ x4 / 2` for a set `S` that is a subset of `Finset.Ioc (3 * x4 / 4) x4`.
That interval has `x4 - 3 * x4 / 4 ≤ x4 / 2` elements as soon as `x4 ≥ 3`, so the
threshold `x3 = 3` works and no information about primes is needed.

Method adapted from the accepted cuts of this route
`Conjectures.Cuts.Task3220bd96a537dfdcf3fc050e` and
`Conjectures.Cuts.Task8fcf1bd18e7ca3ca8ef403a0`, which also exploit the shape of the
formal statement instead of prime input; here the hypothesis fixes the exponent to
`0` and the filter only shrinks an interval of at most a quarter of the range.
-/

namespace Conjectures.Cuts.Task73281d435e3e5bd28d5d4825_aux

/-- The top quarter of the range carries at most half of the points. -/
private lemma two_mul_card_Ioc_le (x4 : ℕ) (hx4 : (3 : ℕ) ≤ x4) :
    2 * (Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4).card ≤ x4 := by
  rw [Nat.card_Ioc]
  omega

/-- Halving in `ℝ` from a doubled natural-number bound. -/
private lemma half_of_two_mul {n m : ℕ} (h : 2 * n ≤ m) :
    (n : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) := by
  have h' : (2 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  linarith

end Conjectures.Cuts.Task73281d435e3e5bd28d5d4825_aux

theorem Conjectures.Cuts.Task73281d435e3e5bd28d5d4825 :
    ∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4 | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x4 ^ x1 ≤ (1 / 2 : ℝ) * ↑x4 := by
  intro x1 hx1
  refine ⟨3, fun x4 hx4 => ?_⟩
  subst hx1
  rw [pow_zero, mul_one]
  have hmul : 2 * {x6 ∈ Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4 | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card ≤ x4 := by
    calc 2 * {x6 ∈ Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4 | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card
        ≤ 2 * (Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4).card :=
            Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
      _ ≤ x4 := Conjectures.Cuts.Task73281d435e3e5bd28d5d4825_aux.two_mul_card_Ioc_le x4 hx4
  exact Conjectures.Cuts.Task73281d435e3e5bd28d5d4825_aux.half_of_two_mul hmul
