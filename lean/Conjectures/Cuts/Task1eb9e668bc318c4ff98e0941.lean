import Mathlib

/-!
Cut `L-goldbach-cut-1eb9e668bc318c4ff98e0941` (route `exceptions`), premise 1/2 of
`L-goldbach-cut-912c938106b5c25f04a60345`.

Method (a counting triviality, no analytic input).  The counted finset is a filtered subset of
`Finset.univ : Finset ((Fin 3 → ↥x9) × (Fin 3 → ↥x9))`, so every one of its filter predicates
(equal polynomial weight, disjoint ranges, the two injectivities) only shrinks it and may be
dropped.  Hence its cardinality is at most `(x9.card) ^ 6`.  Since `x9 ⊆ Icc 1 x7` gives
`x9.card ≤ x7`, and `x7 ≥ 2`, `x3 ≥ 3`, we get `(x9.card) ^ 3 ≤ x7 ^ 3 ≤ x7 ^ x3`, so
`(x9.card) ^ 6 ≤ 1 * x7 ^ x3 * (x9.card) ^ 3`.  Thus `x6 = 1` works and the hypothesis
`4 ≤ x1.natDegree` is not needed.

The counting shape follows the fleet proofs of the sibling cuts
`L-goldbach-cut-81380a381ff412dc43b26bd5` and `L-goldbach-cut-4d282a1201f9723a6d3bd6b7`,
but the exponent `x9.card ^ 3` (rather than `^ 5`) together with `3 ≤ x3` makes the
depressed-cubic divisor argument unnecessary.
-/

theorem Conjectures.Cuts.Task1eb9e668bc318c4ff98e0941 :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         (3 : ℝ) ≤ x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : (Fin (3 : ℕ) → ↥x9) → ℤ := fun (x11 : Fin (3 : ℕ) → ↥x9) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑↑(x11 x12)) x1;                     have x12 : Finset ((Fin (3 : ℕ) → ↥x9) × (Fin (3 : ℕ) → ↥x9)) := Finset.univ;                     ↑{x13 ∈ x12 | x11 x13.1 = x11 x13.2 ∧ (∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15) ∧ Function.Injective x13.1 ∧ Function.Injective x13.2}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (3 : ℕ) := by
  intro x1 _ x3 _ hx3
  refine ⟨1, one_pos, ?_⟩
  intro x7 hx7 x9 hx9 x11 x12
  have hE : {x13 ∈ x12 | x11 x13.1 = x11 x13.2 ∧
      (∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15) ∧
      Function.Injective x13.1 ∧ Function.Injective x13.2} ⊆
      (Finset.univ : Finset ((Fin (3 : ℕ) → ↥x9) × (Fin (3 : ℕ) → ↥x9))) :=
    fun z _ => Finset.mem_univ z
  have h1 : ({x13 ∈ x12 | x11 x13.1 = x11 x13.2 ∧
      (∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15) ∧
      Function.Injective x13.1 ∧ Function.Injective x13.2}).card ≤
      (Finset.univ : Finset ((Fin (3 : ℕ) → ↥x9) × (Fin (3 : ℕ) → ↥x9))).card :=
    Finset.card_le_card hE
  have h2 : ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥x9) × (Fin (3 : ℕ) → ↥x9))).card : ℝ) =
      (x9.card : ℝ) ^ (6 : ℕ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    ring
  have hcard : (x9.card : ℝ) ≤ (x7 : ℝ) := by
    have h : x9.card ≤ (Finset.Icc (1 : ℕ) x7).card := Finset.card_le_card hx9
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : x9.card ≤ x7)
  have hpow : (x9.card : ℝ) ^ (3 : ℕ) ≤ (x7 : ℝ) ^ x3 := by
    calc (x9.card : ℝ) ^ (3 : ℕ) ≤ (x7 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hcard 3
      _ = (x7 : ℝ) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (x7 : ℝ) ^ x3 :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x7)) hx3
  calc (({x13 ∈ x12 | x11 x13.1 = x11 x13.2 ∧
        (∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15) ∧
        Function.Injective x13.1 ∧ Function.Injective x13.2}).card : ℝ)
      ≤ ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥x9) × (Fin (3 : ℕ) → ↥x9))).card : ℝ) := by
        exact_mod_cast h1
    _ = (x9.card : ℝ) ^ (6 : ℕ) := h2
    _ = (x9.card : ℝ) ^ (3 : ℕ) * (x9.card : ℝ) ^ (3 : ℕ) := by ring
    _ ≤ (x7 : ℝ) ^ x3 * (x9.card : ℝ) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 1 * (x7 : ℝ) ^ x3 * (x9.card : ℝ) ^ (3 : ℕ) := by ring
