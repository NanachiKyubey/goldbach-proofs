import Mathlib

-- Cut of L-goldbach-cut-991fba3dc9691a61bf8f6a62 (parent route:
-- L-goldbach-polynomial-triple-collisions), splitting the universal slack x3
-- into the trivial large-slack regime and the analytic core.
--
-- Bottleneck (discussion 5983): for P(X) = X^3 the frozen bound would improve
-- the unconditional exponent for sums of three positive cubes; the missing
-- input is a uniform collision estimate for all nonzero coordinate-sum
-- differences. Existing cuts split by offset shape (run 1795908067906436,
-- live) or by support density (run 1795881367019612, refuted); neither
-- isolates the slack magnitude.
--
-- Key observation: the counted pairs form a subset of all ordered pairs of
-- triples, so their number is at most |A|^6. Since A is a subset of
-- Icc 1 N we have |A| <= N, hence |A|^6 <= N^3 * |A|^3. For x3 >= 3 and
-- N >= 2 >= 1 this gives the frozen bound with constant 1 by pure counting,
-- without inspecting the polynomial or the collision conditions.
--
-- child 1 zh: 大松弛区 x3 >= 3：纯计数界 |A|^6 <= N^3 |A|^3 <= N^x3 |A|^3，常数取 1。
-- child 1 en: Large-slack regime x3 >= 3: counting bound |A|^6 <= N^3 |A|^3 <= N^x3 |A|^3 with constant 1.
-- child 2 zh: 核心区 0 < x3 < 3：真正的多项式碰撞计数难题，保留原结论。
-- child 2 en: Core regime 0 < x3 < 3: the genuine polynomial collision counting problem, unchanged conclusion.
--
-- Combination: case split on 3 <= x3; the two premises cover all x3 > 0.
-- Sources: discussion 5983 (Wooley, Sums of three cubes); verified counting
-- pattern from Conjectures.Cuts.Task8bdf52818d6dd27fd7783c16.

theorem Conjectures.Cuts.Cut61ece3df85de79c7540e1054
    (h₁ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (3 : ℝ) ≤ x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1; have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12); have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ; ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 < (3 : ℝ) → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1; have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12); have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ; ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro x1 hdeg x3 hx3
  by_cases hbig : (3 : ℝ) ≤ x3
  · exact h₁ x1 hdeg x3 hbig
  · have hsmall : x3 < (3 : ℝ) := by linarith
    exact h₂ x1 hdeg x3 hx3 hsmall