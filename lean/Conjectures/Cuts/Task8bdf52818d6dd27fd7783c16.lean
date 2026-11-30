import Mathlib

/-!
# Cut `L-goldbach-cut-8bdf52818d6dd27fd7783c16`

Premise 1/2 of `L-goldbach-quartic-progression-goldbach-values`.

The statement fixes an integer polynomial `x1` and an exponent slack `x2 ≥ 1 / 4`, and
asks for a constant `x4 > 0` such that for every range `x5 ≥ 2` and every triple of
residue data `x7, x8, x9` the number of `n ∈ [1, x5]` with
`x7 ∣ 2 x1(n) - x8 - x9` that are *not* a sum of two primes in the prescribed
residue classes is at most `x4 * x5 ^ (3 / 4 + x2)`.

The exponent is the point: since `x2 ≥ 1 / 4`, the exponent `3 / 4 + x2` is at
least `1`, so for `x5 ≥ 2 ≥ 1` the right-hand side with `x4 = 1` is at least `x5`.
The counted set is a subtype of `↥(Finset.Icc 1 x5)`, whose cardinality is `x5`, so
the purely combinatorial bound `#S ≤ x5 ≤ 1 * x5 ^ (3 / 4 + x2)` holds for every
polynomial and every residue data.  The divisibility condition and the Goldbach
condition on the elements of the set are never inspected.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task8bdf52818d6dd27fd7783c16 :
∀ (x1 : Polynomial ℤ) (x2 : ℝ),   (1 / 4 : ℝ) ≤ x2 →     ∃ (x4 : ℝ),       (0 : ℝ) < x4 ∧         ∀ (x5 : ℕ),           (2 : ℕ) ≤ x5 →             ∀ (x7 x8 x9 : ℕ),               have x10 : ℕ → Prop := fun (x10 : ℕ) =>                 have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10) x1;                 ↑x7 ∣ x11 - ↑x8 - ↑x9 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ ↑x12 + ↑x13 = x11 ∧ x12 % x7 = x8 ∧ x13 % x7 = x9;               ↑(Nat.card { x11 : ↥(Finset.Icc (1 : ℕ) x5) // x10 ↑x11 }) ≤ x4 * ↑x5 ^ ((3 / 4 : ℝ) + x2) := by
  intro x1 x2 hx2
  refine ⟨1, by norm_num, ?_⟩
  intro x5 hx5 x7 x8 x9
  dsimp only
  trans ((x5 : ℕ) : ℝ)
  · refine Nat.cast_le.mpr ?_
    refine le_trans
      (Nat.card_le_card_of_injective (f := fun x => x.1) Subtype.val_injective) ?_
    rw [Nat.card_eq_finsetCard, Nat.card_Icc]
    omega
  · have hx5r : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x5)
    have hexp : (1 : ℝ) ≤ (3 / 4 : ℝ) + x2 := by linarith
    have hpow : (x5 : ℝ) ≤ (x5 : ℝ) ^ ((3 / 4 : ℝ) + x2) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx5r hexp
      rwa [Real.rpow_one] at h
    linarith
