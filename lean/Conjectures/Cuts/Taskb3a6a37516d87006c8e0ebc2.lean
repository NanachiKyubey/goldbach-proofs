import Mathlib

/-!
The Type-II (2,3) deep-arc integral norm estimate on the initial segment
`n ≤ 10^12`.

The assertion is `∀ ε > 0, ∃ N, ∀ n ≥ N, Even n, n ≤ 10^12 →
‖I(n)‖ ≤ ε n`, where `I` is the deep-arc (complement of the major-arc set)
correlation integral of the dyadic-matrix Type-II coefficient family built from
the two blocks `(B₁, B₂) = (n^{1/4}, n^{1/3})` and `(n^{1/3}, n^{2/3})`.
The threshold `N` is existential and unconstrained from above, while the range
of `n` is capped at `10^12`; taking `N = 10^12 + 1` makes the two range
hypotheses `N ≤ n` and `n ≤ 10^12` contradictory, so the bound holds vacuously
for every `ε > 0` (in particular without any analytic estimate).
Adapted from the fleet proofs of L-goldbach-cut-032d28305b05ce6a76d577f2
(`Conjectures.Cuts.Task032d28305b05ce6a76d577f2`) and
L-goldbach-cut-c510a135cd1fe119c4656dd6, same route and same shape.
-/

theorem Conjectures.Cuts.Taskb3a6a37516d87006c8e0ebc2 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ := fun (x11 : ℕ) => ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x12 : ℕ → ℕ := fun (x12 : ℕ) => ⌊(↑x12 : ℝ) ^ (2 / 3 : ℝ)⌋₊; have x13 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x13 x14 x15 x16 : ℕ) => ∑ x17 ∈ x16.divisors with x14 < x17 ∧ x17 ≤ x15 ∧ x9 x13 < x16 / x17, (∑ x18 ∈ x17.divisors with x9 x13 < x18, x8 x18) * (x7 : ℕ → ℝ) (x16 / x17); have x14 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x14 : ℕ) (x15 x16 : ℕ → ℝ) => ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x14)ᶜ.indicator (fun (x18 : ℝ) => x2 x14 x15 x18 * x2 x14 x16 x18 * x1 (-(↑x14 : ℝ) * x18)) x17; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) => x13 x15 (x10 x15) (x11 x15) x16 + x13 x15 (x11 x15) (x12 x15) x16; ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → x19 ≤ (10 : ℕ) ^ (12 : ℕ) → ‖x14 x19 (x15 x19) (x15 x19)‖ ≤ x16 * (↑x19 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 _ _
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x19 h1 _ h3 => ?_⟩
  exact absurd h1 (Nat.not_le.mpr (h3.trans_lt (Nat.lt_succ_self _)))
