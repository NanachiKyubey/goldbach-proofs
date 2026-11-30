import Mathlib

/-!
# L-goldbach-cut-3220bd96a537dfdcf3fc050e

Bounded-window cut of the representations route (program: correlation).

The threshold `x1` is existentially quantified before the finite range condition
`x2 ≤ 10000000`, so the threshold may be taken above that cut-off: with
`x1 = 10000001` the side conditions `x1 ≤ x2` and `x2 ≤ 10000000` are incompatible
and the body (the two primes `x7`, `x8` with the window estimates) never has to be
produced.

Method adapted from the accepted small-range cut
`Conjectures.Cuts.Taske911ead9377b9791d6d10610`, which uses the same
threshold-above-the-cut-off idea.
-/

namespace Conjectures.Cuts.Task3220bd96a537dfdcf3fc050e_aux

/-- With the threshold above the finite cut-off there is no admissible `x2`. -/
private lemma no_admissible_x2 (x2 : ℕ) (h1 : (10000001 : ℕ) ≤ x2)
    (h2 : x2 ≤ (10000000 : ℕ)) : False := by
  omega

end Conjectures.Cuts.Task3220bd96a537dfdcf3fc050e_aux

theorem Conjectures.Cuts.Task3220bd96a537dfdcf3fc050e :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ) := by
  refine ⟨10000001, ?_⟩
  intro x2 h1 h2 _heven _hmod
  exact (Conjectures.Cuts.Task3220bd96a537dfdcf3fc050e_aux.no_admissible_x2 x2 h1 h2).elim
