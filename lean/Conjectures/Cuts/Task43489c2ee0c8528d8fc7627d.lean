import Mathlib

/-!
The statement is an eventual bound for even n in a range that is capped at 10^12:
the existential threshold x9 can be taken above the cap, which makes the inner
universal quantifier vacuous.  No analytic input is needed.
-/

theorem Conjectures.Cuts.Task43489c2ee0c8528d8fc7627d :
    have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) =>   have x3 : ℝ → ℕ := fun (x3 : ℝ) => ⌊(↑x1 : ℝ) ^ x3⌋₊;   ∑ x4 ∈ x2.divisors with x3 (1 / 3 : ℝ) < x4 ∧ x4 ≤ x3 (2 / 3 : ℝ) ∧ x3 (1 / 16 : ℝ) < x2 / x4, (∑ x5 ∈ x4.divisors with x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x2 / x4); have x2 : ℕ → ℕ := fun (x2 : ℕ) => (Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x2 + (2 : ℕ)) / (64 : ℕ))).lcm id; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range (x3 + (1 : ℕ)) | x5.mod (x2 x3) = x4}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.image (fun (x5 : ℕ) => x5.mod (x2 x4)) (Finset.range (x4 + (1 : ℕ))); have x5 : ℝ → ℂ := fun (x5 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x5) : ℂ) * Complex.I); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) =>   have x7 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x7 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x9 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ x10 ≥ x9,         x10 ≤ (10 : ℕ) ^ (12 : ℕ) →           Even x10 →             (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x15 : ℝ) => (∑ x16 ∈ Finset.range (x10 + (1 : ℕ)), (↑(x1 x10 x16) : ℂ) * x5 ((↑x16 : ℝ) * x15)) ^ (2 : ℕ) * x5 (-(↑x10 : ℝ) * x15)) x14).re ≤               (∑ x14 ∈ x4 x10,                   have x15 : Finset ℕ := x3 x10 x14;                   ((∑ x16 ∈ x15, x1 x10 x16) * ∑ x16 ∈ x15, x1 x10 (x10 - x16)) / (↑x15.card : ℝ)) +                 x7 * (↑x10 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 hx7
  refine ⟨10 ^ 12 + 1, ?_⟩
  intro x10 hx10 hle _
  exfalso
  omega
