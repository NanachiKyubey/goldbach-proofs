import Mathlib

/-!
Cut `L-goldbach-cut-1084863623350a132b92de9d` (route `exceptions`), premise 1/2 of
`L-goldbach-cut-c14b9bc500dd29d540343781`.

Method.  The two hypotheses `(2 : ℕ) ≤ x6` and `x6 ≤ (2 : ℕ)` pin the range parameter to
`x6 = 2`, so `x9 ⊆ Finset.Icc 1 2` has at most two elements and the whole family of
four-tuples `x12 = x9 ^ Fin 4` has at most `2 ^ 4 = 16` elements.  The exceptional set that is
counted is a filtered subset of `x15 ⊆ x14 ⊆ x12 × x12`, so its cardinality is at most
`x9.card ^ 8 ≤ 8 * x9.card ^ 5` (using `x9.card ≤ 2`), and `8 * x9.card ^ 5 ≤ x5 * 2 ^ x3 *
x9.card ^ 5` for `x5 = 8`, because `2 ^ x3 ≥ 1` for `x3 > 0`.  No number-theoretic input and
no property of the cubic polynomial `x1` is needed: the filtration conditions only shrink the
counted set.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task1084863623350a132b92de9d_aux

end Conjectures.Cuts.Task1084863623350a132b92de9d_aux

theorem Conjectures.Cuts.Task1084863623350a132b92de9d :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11) x1;                     have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x9;                     have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), x11 (x13 x14);                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 x15.1 ≠ x14.2 x15.2};                     have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → x15.1 x16.1 + x15.1 x16.2 ≠ x15.2 x17.1 + x15.2 x17.2 ∧ x15.1 x16.1 ^ (2 : ℕ) + x15.1 x16.2 ^ (2 : ℕ) ≠ x15.2 x17.1 ^ (2 : ℕ) + x15.2 x17.2 ^ (2 : ℕ)};                     let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11 (x16.1 x17.1) = x11 (x16.2 x17.2);                     let x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x19 : Fin (4 : ℕ) × Fin (4 : ℕ)), x18.1 ≠ x18.2 ∧ x19.1 ≠ x19.2 ∧ x11 (x17.1 x18.1) + x11 (x17.1 x18.2) = x11 (x17.2 x19.1) + x11 (x17.2 x19.2);                     ↑{x18 ∈ x15 | (¬x16 x18 ∧ ¬x17 x18) ∧ ¬(∑ x19 : Fin (4 : ℕ), x18.1 x19 = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ∧ ∑ x19 : Fin (4 : ℕ), x18.1 x19 ^ (2 : ℕ) = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ^ (2 : ℕ))}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (5 : ℕ) := by
  intro x1 _hdeg x3 hx3
  refine ⟨(8 : ℝ), by norm_num, ?_⟩
  intro x6 h6a h6b
  have hx6 : x6 = 2 := by omega
  subst hx6
  intro x9 hx9
  intros a11 a12 a13 a14 a15 a16 a17
  -- cardinality chain: counted set ⊆ a15 ⊆ a14 ⊆ a12 × a12
  have hc1 : ({x18 ∈ a15 | (¬a16 x18 ∧ ¬a17 x18) ∧
        ¬(∑ x19 : Fin (4 : ℕ), x18.1 x19 = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ∧
          ∑ x19 : Fin (4 : ℕ), x18.1 x19 ^ (2 : ℕ) = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ^ (2 : ℕ))}).card
      ≤ a15.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc2 : a15.card ≤ a14.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc3 : a14.card ≤ (a12.product a12).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc4 : (a12.product a12).card = a12.card * a12.card := Finset.card_product a12 a12
  have hc5 : a12.card = x9.card ^ (4 : ℕ) := by
    rw [Fintype.card_piFinset]
    simp
  have hcard : ({x18 ∈ a15 | (¬a16 x18 ∧ ¬a17 x18) ∧
        ¬(∑ x19 : Fin (4 : ℕ), x18.1 x19 = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ∧
          ∑ x19 : Fin (4 : ℕ), x18.1 x19 ^ (2 : ℕ) = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ^ (2 : ℕ))}).card
      ≤ x9.card ^ (8 : ℕ) := by
    have : ({x18 ∈ a15 | (¬a16 x18 ∧ ¬a17 x18) ∧
        ¬(∑ x19 : Fin (4 : ℕ), x18.1 x19 = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ∧
          ∑ x19 : Fin (4 : ℕ), x18.1 x19 ^ (2 : ℕ) = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ^ (2 : ℕ))}).card
        ≤ a12.card * a12.card := hc1.trans (hc2.trans (hc3.trans (le_of_eq hc4)))
    rwa [hc5, ← pow_add] at this
  -- `x9 ⊆ Icc 1 2` gives `x9.card ≤ 2`
  have hn2 : x9.card ≤ 2 := by
    have := Finset.card_le_card hx9
    rwa [Nat.card_Icc] at this
  have hn2R : (x9.card : ℝ) ≤ 2 := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ (x9.card : ℝ) := Nat.cast_nonneg _
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ x3 := Real.one_le_rpow (by norm_num) (le_of_lt hx3)
  have hcub : (x9.card : ℝ) ^ (3 : ℕ) ≤ 8 := by
    have := pow_le_pow_left₀ hn0 hn2R (3 : ℕ)
    norm_num at this
    exact this
  calc (↑({x18 ∈ a15 | (¬a16 x18 ∧ ¬a17 x18) ∧
        ¬(∑ x19 : Fin (4 : ℕ), x18.1 x19 = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ∧
          ∑ x19 : Fin (4 : ℕ), x18.1 x19 ^ (2 : ℕ) = ∑ x19 : Fin (4 : ℕ), x18.2 x19 ^ (2 : ℕ))}).card : ℝ)
      ≤ (x9.card : ℝ) ^ (8 : ℕ) := by exact_mod_cast hcard
    _ = (x9.card : ℝ) ^ (5 : ℕ) * (x9.card : ℝ) ^ (3 : ℕ) := by ring
    _ ≤ (x9.card : ℝ) ^ (5 : ℕ) * 8 := by
        exact mul_le_mul_of_nonneg_left hcub (pow_nonneg hn0 5)
    _ ≤ (x9.card : ℝ) ^ (5 : ℕ) * (8 * (2 : ℝ) ^ x3) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hn0 5)
    _ = (8 : ℝ) * (2 : ℝ) ^ x3 * (x9.card : ℝ) ^ (5 : ℕ) := by ring
