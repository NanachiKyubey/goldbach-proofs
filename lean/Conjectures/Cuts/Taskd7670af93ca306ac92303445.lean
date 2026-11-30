import Mathlib

/-!
# Cut `L-goldbach-cut-d7670af93ca306ac92303445`

Same-order exceptional count on `10^12 < x8 ≤ 10^14` for cubic polynomials.

Method.  The exponent witness `x7` is existentially quantified *before* the counting variable
`x8`, and `x8` is bounded above by `10^14`; only `10^12 < x8` is required from below.  Hence a
single large constant works: take `x7 = 10^14`.

The counted set is the set of `n ∈ Finset.Icc 1 x8` for which `2 · x1.eval n` has no balanced
Goldbach representation; it is a subset of `Set.Icc 1 x8`, whose `ncard` is `x8 + 1 - 1 = x8`
(`Set.ncard_le_ncard`, `Set.ncard_Icc_nat`).  So the left-hand side is at most `x8 ≤ 10^14`.

On the right-hand side, `0 < x4` gives `0 ≤ 5/8 + x4` and `10^12 < x8` gives `1 ≤ x8`, so
`Real.one_le_rpow` yields `1 ≤ x8 ^ (5/8 + x4)`, whence
`10^14 ≤ 10^14 · x8 ^ (5/8 + x4)`.

No property of the polynomial `x1` (`natDegree = 3`, positive leading coefficient) and no
Goldbach, sieve or prime-distribution input is needed: the upper bound `x8 ≤ 10^14` on the
quantified range absorbs the whole estimate.  Self-contained (Mathlib only).
-/

theorem Conjectures.Cuts.Taskd7670af93ca306ac92303445 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (10 : ℕ) ^ (12 : ℕ) < x8 →                     x8 ≤ (10 : ℕ) ^ (14 : ℕ) →                       have x11 : ℕ → Prop := fun (x11 : ℕ) =>                         have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11 : ℤ) x1;                         ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ (↑x13 : ℤ) + (↑x14 : ℤ) = x12 ∧ |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ);                       (↑{x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x8 ∧ x11 x12}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro x1 _ _ x4 hx4 _
  refine ⟨(10 : ℝ) ^ (14 : ℕ), by positivity, ?_⟩
  intro x8 hx8lo hx8hi
  dsimp only
  have hsub : {x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x8 ∧
      ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧
        (↑x13 : ℤ) + (↑x14 : ℤ) = (2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1 ∧
        |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ ((2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1) ^ (2 : ℕ)} ⊆
      Set.Icc (1 : ℕ) x8 := by
    intro n hn
    exact Finset.mem_Icc.mp hn.1
  have hcard : ({x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x8 ∧
      ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧
        (↑x13 : ℤ) + (↑x14 : ℤ) = (2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1 ∧
        |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ ((2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1) ^ (2 : ℕ)} :
        Set ℕ).ncard ≤ x8 := by
    calc _ ≤ (Set.Icc (1 : ℕ) x8).ncard := Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
      _ = x8 + 1 - 1 := Set.ncard_Icc_nat 1 x8
      _ = x8 := by omega
  have h1 : (1 : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x8)
  have h2 : (0 : ℝ) ≤ (5 / 8 : ℝ) + x4 := by linarith
  have h3 : (1 : ℝ) ≤ (x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := Real.one_le_rpow h1 h2
  have hx8R : (x8 : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := by exact_mod_cast hx8hi
  calc (↑({x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x8 ∧
      ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧
        (↑x13 : ℤ) + (↑x14 : ℤ) = (2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1 ∧
        |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ ((2 : ℤ) * Polynomial.eval (↑x12 : ℤ) x1) ^ (2 : ℕ)} :
        Set ℕ).ncard : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast hcard
    _ ≤ (10 : ℝ) ^ (14 : ℕ) := hx8R
    _ ≤ (10 : ℝ) ^ (14 : ℕ) * (x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by nlinarith
