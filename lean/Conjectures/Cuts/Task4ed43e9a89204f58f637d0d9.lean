import Mathlib

/-!
Premise 1/2 of the cut L-goldbach-cut-ccf7b5ffa2a528df92f758d9.

The assertion is `∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → n ≤ 1000 →
‖I(n)‖ ≤ ε n`, where `I` is the minor-arc correlation integral built from the
dyadic-matrix coefficient family.  The threshold `N` is existential and
unconstrained from above, while the range of `n` is capped at `1000`; taking
`N = 1001` makes the two range hypotheses `N ≤ n` and `n ≤ 1000`
contradictory, so the bound holds vacuously for every `ε > 0` (in particular
without any analytic estimate).  Adapted from the fleet proof of
L-goldbach-cut-61461e7d8f3db914b5bfc66f
(`Conjectures.Cuts.Task61461e7d8f3db914b5bfc66f`), same route and same shape.
-/

theorem Conjectures.Cuts.Task4ed43e9a89204f58f637d0d9 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x11 : ℕ → ℕ := fun (x11 : ℕ) => ⌊(↑x11 : ℝ) ^ (2 / 3 : ℝ)⌋₊; have x12 : ℕ → ℕ → ℝ := fun (x12 x13 : ℕ) => ∑ x14 ∈ x13.divisors with x10 x12 < x14 ∧ x14 ≤ x11 x12 ∧ x9 x12 < x13 / x14, (∑ x15 ∈ x14.divisors with x9 x12 < x15, x8 x15) * (x7 : ℕ → ℝ) (x13 / x14); have x13 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x13 : ℕ) (x14 x15 : ℕ → ℝ) => ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x13)ᶜ.indicator (fun (x17 : ℝ) => x2 x13 x14 x17 * x2 x13 x15 x17 * x1 (-(↑x13 : ℝ) * x17)) x16; ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → x17 ≤ (1000 : ℕ) → ‖x13 x17 (x12 x17) (x12 x17)‖ ≤ x14 * (↑x17 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 _
  refine ⟨1001, fun x17 h1 _ h2 => ?_⟩
  exact absurd h1 (Nat.not_le.mpr (h2.trans_lt (Nat.lt_succ_self 1000)))
