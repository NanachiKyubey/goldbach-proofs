import Mathlib

/-!
# Premise 1/2 of the cut `L-goldbach-cut-e9f6502da9cbd24625d1a6cc`

Method (adapted from the accepted cut proof `Conjectures.Cuts.Task1084863623350a132b92de9d`).
The two side conditions `(2 : ℕ) ≤ x6` and `x6 ≤ (2 : ℕ)` pin the range parameter to
`x6 = 2`, so `x9 ⊆ Finset.Icc 1 2` has at most two elements and the family of four-tuples
`x11 = x9 ^ Fin 4` has at most `2 ^ 4 = 16` elements.  The counted set is a filtered subset of
`x11 × x11`, so its cardinality is at most `x11.card ^ 2 = x9.card ^ 8`.  Since `x9.card ≤ 2`
we have `x9.card ^ 4 ≤ 16`, hence

  `x9.card ^ 8 = x9.card ^ 4 * x9.card ^ 4 ≤ x9.card ^ 4 * 16 ≤ x9.card ^ 4 * (16 * 2 ^ x3)`,

the last step because `2 ^ x3 ≥ 1` for `x3 > 0`.  Thus `x5 = 16` is a witness.  No property of
the polynomial `x1` and no number-theoretic input is needed: the filtration conditions only
shrink the counted set.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task3aa06f86f112c6f02b9a2720_aux

end Conjectures.Cuts.Task3aa06f86f112c6f02b9a2720_aux

theorem Conjectures.Cuts.Task3aa06f86f112c6f02b9a2720 :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     (↑{x12 ∈ x11.product x11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x9.card : ℝ) ^ (4 : ℕ) := by
  intro x1 _hdeg x3 hx3
  refine ⟨(16 : ℝ), by norm_num, ?_⟩
  intro x6 h6a h6b
  have hx6 : x6 = 2 := by omega
  subst hx6
  intro x9 hx9
  intro a11
  -- cardinality chain: the counted set is a filtered subset of `a11 × a11`
  have hc1 : ({x12 ∈ a11.product a11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}).card
      ≤ (a11.product a11).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc4 : (a11.product a11).card = a11.card * a11.card := Finset.card_product a11 a11
  have hc5 : a11.card = x9.card ^ (4 : ℕ) := by
    rw [Fintype.card_piFinset]
    simp
  have hcard : ({x12 ∈ a11.product a11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}).card
      ≤ x9.card ^ (8 : ℕ) := by
    have hthis := hc1.trans (le_of_eq hc4)
    rwa [hc5, ← pow_add] at hthis
  -- `x9 ⊆ Icc 1 2` gives `x9.card ≤ 2`
  have hn2 : x9.card ≤ 2 := by
    have hsub := Finset.card_le_card hx9
    rwa [Nat.card_Icc] at hsub
  have hn2R : (x9.card : ℝ) ≤ 2 := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ (x9.card : ℝ) := Nat.cast_nonneg _
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ x3 := Real.one_le_rpow (by norm_num) (le_of_lt hx3)
  have h4 : (x9.card : ℝ) ^ (4 : ℕ) ≤ 16 := by
    have hp := pow_le_pow_left₀ hn0 hn2R (4 : ℕ)
    norm_num at hp
    exact hp
  calc (↑({x12 ∈ a11.product a11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}).card : ℝ)
      ≤ (x9.card : ℝ) ^ (8 : ℕ) := by exact_mod_cast hcard
    _ = (x9.card : ℝ) ^ (4 : ℕ) * (x9.card : ℝ) ^ (4 : ℕ) := by ring
    _ ≤ (x9.card : ℝ) ^ (4 : ℕ) * 16 :=
        mul_le_mul_of_nonneg_left h4 (pow_nonneg hn0 4)
    _ ≤ (x9.card : ℝ) ^ (4 : ℕ) * (16 * (2 : ℝ) ^ x3) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hn0 4)
    _ = (16 : ℝ) * (2 : ℝ) ^ x3 * (x9.card : ℝ) ^ (4 : ℕ) := by ring
