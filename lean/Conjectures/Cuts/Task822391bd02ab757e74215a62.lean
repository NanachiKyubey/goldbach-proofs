import Mathlib

/-- Premise 1/2 of the cut of `L-goldbach-cut-c5a66d65be2faf3e7350a95a`
(route `vaughan-bilinear`, program `correlation`).

The quantified statement bounds the bilinear form `x1 Λ x14 (x7^2)` minus the
square-denominator main term `x2 x14 x7` only for `x14 ≤ x6` with
`x5 ≤ x6` and `x6 ≤ 10^12`.  Since the threshold `x5` is existential and is
chosen before `x6`, taking `x5 = 10^12 + 1` makes the two side conditions
`x5 ≤ x6` and `x6 ≤ 10^12` incompatible, so the bound holds vacuously
for every `x3 > 0`, every prime `x7` and every `x14`. -/
theorem Conjectures.Cuts.Task822391bd02ab757e74215a62 :
    have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x6 ≤ (10 : ℕ) ^ (12 : ℕ) → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x14 ≤ x6, x1 (fun (x16 : ℕ) => ArithmeticFunction.vonMangoldt x16) x14 (x7 ^ (2 : ℕ)) - x2 x14 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ) :=
  fun _ _ => ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun _ _ h1 h2 => absurd h2 (by omega)⟩
