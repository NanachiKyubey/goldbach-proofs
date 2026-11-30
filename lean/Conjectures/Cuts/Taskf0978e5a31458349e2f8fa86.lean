import Mathlib

/-!
# Cut `L-goldbach-cut-f0978e5a31458349e2f8fa86`

The initial finite segment `2 ≤ N ≤ 1000` of the exceptions route.

The statement asks for a constant `x6 > 0` (depending on the cubic `x1` and on the
exponent slack `x4 > 0`) bounding the counting function of bad integers
`n ≤ x7` by `x6 * x7 ^ (5/8 + x4)`, for every `x7` in the finite range
`2 ≤ x7 ≤ 1000`.

The range is nonempty, so no vacuity trick is available; instead one uses the
trivial finite-range bound.  The set counted is a filtered subset of
`Finset.Icc 1 x7`, whose cardinality is `x7 ≤ 1000`.  On the other hand, since
`x7 ≥ 2 ≥ 1` and the exponent `5/8 + x4` is positive, `x7 ^ (5/8 + x4) ≥ 1`, so
the explicit constant `x6 = 1000` already dominates:

`(card : ℝ) ≤ x7 ≤ 1000 = 1000 * 1 ≤ 1000 * x7 ^ (5/8 + x4)`.

Note that the counting predicate, the polynomial hypotheses and the
`DecidablePred` instance are never inspected: the bound is purely combinatorial
and holds for every cubic `x1` and every `x4 > 0`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Taskf0978e5a31458349e2f8fa86 :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   x7 ≤ (1000 : ℕ) →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro x1 _ _ x4 hx4
  refine ⟨1000, by norm_num, ?_⟩
  intro x7 h2 h1000
  dsimp only
  intro _
  have hx7 : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x7)
  have hpow : (1 : ℝ) ≤ (x7 : ℝ) ^ ((5 / 8 : ℝ) + x4) := Real.one_le_rpow hx7 (by linarith)
  calc ((Finset.filter _ (Finset.Icc (1 : ℕ) x7)).card : ℝ)
      ≤ ((Finset.Icc (1 : ℕ) x7).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (x7 : ℝ) := by simp
    _ ≤ 1000 := by exact_mod_cast h1000
    _ ≤ 1000 * (x7 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by linarith
