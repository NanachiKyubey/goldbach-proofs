import Mathlib

/-!
# Cut `L-goldbach-cut-caa79036b3edb1fa0b12563e`

The counting bound for the cubic Goldbach exception set, restricted to exponent parameter `x4 > 1`.

Method (pure cardinality, no Goldbach/sieve input).  Since `x4 > 1`, the exponent `5/8 + x4`
exceeds `1`, so for every `x8 ≥ 2` we have `(x8 : ℝ) ≤ (x8 : ℝ) ^ (5/8 + x4)`.  The exception set is
a `Finset.filter` of `Finset.Icc 1 x8`, so its cardinality is at most
`(Finset.Icc 1 x8).card = x8 - 1 + 1 = x8`.  Hence the witness `x7 = 1` works for every `x8`
(indeed for every `x8 ≥ 1`), uniformly in `x1` and `x4`.  The hypotheses on the cubic `x1` are not
needed.  Self-contained (Mathlib only); the `have x11` of the statement is introduced by `intro`.
-/

theorem Conjectures.Cuts.Taskcaa79036b3edb1fa0b12563e :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           (1 : ℝ) < x4 →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     (1000 : ℕ) < x8 →                       have x11 : ℕ → Prop := fun (x11 : ℕ) =>                         have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11 : ℤ) x1;                         ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ (↑x13 : ℤ) + (↑x14 : ℤ) = x12 ∧ |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ);                       ∀ [x12 : DecidablePred x11], (↑(Finset.filter x11 (Finset.Icc (1 : ℕ) x8)).card : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro x1 _ _ x4 _ hx4
  refine ⟨1, by norm_num, ?_⟩
  intro x8 hx8 _ x11 _
  have he : (1 : ℝ) ≤ 5 / 8 + x4 := by linarith
  have hcard : (Finset.filter x11 (Finset.Icc (1 : ℕ) x8)).card ≤ x8 := by
    have h1 := Finset.card_le_card (Finset.filter_subset x11 (Finset.Icc (1 : ℕ) x8))
    rw [Nat.card_Icc] at h1
    omega
  have hcr : ((Finset.filter x11 (Finset.Icc (1 : ℕ) x8)).card : ℝ) ≤ (x8 : ℝ) := by
    exact_mod_cast hcard
  have hpow : (x8 : ℝ) ≤ (x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
    have hx : (1 : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast (show (1 : ℕ) ≤ x8 by omega)
    have h := Real.rpow_le_rpow_of_exponent_le hx he
    simpa using h
  linarith
