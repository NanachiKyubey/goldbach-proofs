import Mathlib

/-!
# Cut of `L-goldbach-cut-b7a7347d29213033ff6791b9`

The frozen statement asks: for every `ε > 0`, for a threshold beyond which the norm of the
von Mangoldt sum, taken off the wide arcs and at the scale `n`, is at most `n^(3/4 + ε)`.

This is an `o(1)` estimate in the error parameter, so it is split over the size of `ε`.  The hard
half is the small-`ε` range, where the sum has to fit inside `n^(3/4 + ε)` with a small `ε`; the
large-`ε` range is the cheap tail.  The two halves cover every `ε > 0`, and each supplies its own
threshold.

* `h₁` (small `ε`): for every `0 < ε ≤ 1` there is a threshold beyond which the bound holds.
* `h₂` (large `ε`): the same bound for every `ε > 1`.

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `ε ≤ 1`.
-/

-- child 1 zh: 对每个 0 < ε ≤ 1，存在阈值，使得主弧之外的 von Mangoldt 和的范数不超过 n^(3/4+ε)。
-- child 1 en: For every 0 < ε ≤ 1 there is a threshold beyond which the norm of the von Mangoldt sum off the wide arcs is at most n^(3/4+ε).
-- child 2 zh: 同一下界对每个 ε > 1 成立。
-- child 2 en: The same bound ‖sum‖ ≤ n^(3/4+ε) holds for every ε > 1.

theorem Conjectures.Cuts.Cut8a7859a9e2bea8799e6e238b
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → x7 ≤ (1 : ℝ) → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7))
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → (1 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)) := by
  intro x1 x2 x3 x4 x5 x6
  intro x7 hpos
  by_cases hle : x7 ≤ (1 : ℝ)
  · obtain ⟨N₁, hN₁⟩ := h₁ x7 hpos hle
    refine ⟨N₁, ?_⟩
    intro x10 hx10
    exact hN₁ x10 hx10
  · obtain ⟨N₂, hN₂⟩ := h₂ x7 hpos (lt_of_not_ge hle)
    refine ⟨N₂, ?_⟩
    intro x10 hx10
    exact hN₂ x10 hx10
