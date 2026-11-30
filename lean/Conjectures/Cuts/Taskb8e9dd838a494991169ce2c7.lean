import Mathlib

/-!
# Cut `L-goldbach-cut-b8e9dd838a494991169ce2c7`

Quartic polynomial, exponent offset `x4 > 1`.

Method.  The exponent witness `x7` is chosen before the counting variable `x8`, and `x4 > 1`
forces the exponent `3/4 + x4 > 7/4 > 1`.  Since `2 ≤ x8`, the base `x8` is at least `1`, so
`Real.rpow_le_rpow_of_exponent_le` gives `x8 = x8 ^ 1 ≤ x8 ^ (3/4 + x4)`.  The counted set is a
subset of `Finset.Icc 1 x8`, whose cardinality is `x8`, so `x7 = 1` works.

No property of `x1` (degree, leading coefficient) and no Goldbach, sieve or prime-distribution
input is used.  Self-contained (Mathlib only).
-/

theorem Conjectures.Cuts.Taskb8e9dd838a494991169ce2c7 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           (1 : ℝ) < x4 →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ (x10 x11 x12 : ℕ),                       x10 = (1 : ℕ) →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x18 : ℕ → Prop := fun (x18 : ℕ) =>                                   have x19 : ℤ := (2 : ℤ) * Polynomial.eval (↑x18) x1;                                   ↑x10 ∣ x19 - ↑x11 - ↑x12 ∧ ¬∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ ↑x20 + ↑x21 = x19 ∧ x20 % x10 = x11 ∧ x21 % x10 = x12;                                 ∀ [x19 : DecidablePred x18], ↑(Finset.filter x18 (Finset.Icc (1 : ℕ) x8)).card ≤ x7 * ↑x8 ^ ((3 / 4 : ℝ) + x4) := by
  intro x1 _ _ x4 _ hx4
  refine ⟨1, one_pos, ?_⟩
  intro x8 hx8 x10 x11 x12 _ _ _ _ _ _
  intro _
  have hcard : (Finset.filter (fun (n : ℕ) =>
      (↑x10 : ℤ) ∣ (2 : ℤ) * Polynomial.eval (↑n : ℤ) x1 - ↑x11 - ↑x12 ∧
        ¬∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧
          (↑x20 : ℤ) + (↑x21 : ℤ) = (2 : ℤ) * Polynomial.eval (↑n : ℤ) x1 ∧
          x20 % x10 = x11 ∧ x21 % x10 = x12) (Finset.Icc (1 : ℕ) x8)).card ≤ x8 := by
    calc _ ≤ (Finset.Icc (1 : ℕ) x8).card := Finset.card_filter_le _ _
      _ = x8 := by rw [Nat.card_Icc]; omega
  have h1 : (1 : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x8)
  have hexp : (1 : ℝ) ≤ (3 / 4 : ℝ) + x4 := by linarith
  have hrpow : (x8 : ℝ) ≤ (x8 : ℝ) ^ ((3 / 4 : ℝ) + x4) := by
    have := Real.rpow_le_rpow_of_exponent_le h1 hexp
    simpa [Real.rpow_one] using this
  calc ((Finset.filter (fun (n : ℕ) =>
      (↑x10 : ℤ) ∣ (2 : ℤ) * Polynomial.eval (↑n : ℤ) x1 - ↑x11 - ↑x12 ∧
        ¬∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧
          (↑x20 : ℤ) + (↑x21 : ℤ) = (2 : ℤ) * Polynomial.eval (↑n : ℤ) x1 ∧
          x20 % x10 = x11 ∧ x21 % x10 = x12) (Finset.Icc (1 : ℕ) x8)).card : ℝ)
      ≤ (x8 : ℝ) := by exact_mod_cast hcard
    _ ≤ (x8 : ℝ) ^ ((3 / 4 : ℝ) + x4) := hrpow
    _ = 1 * (x8 : ℝ) ^ ((3 / 4 : ℝ) + x4) := by ring
