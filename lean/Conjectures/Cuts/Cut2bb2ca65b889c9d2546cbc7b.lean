import Mathlib

-- child 1 zh: 冻结的中心对数二次窗下界，附加已由 x2 > 0 蕴含的冗余条件。
-- child 1 en: The frozen central log-squared window lower bound, plus a redundant condition already implied by x2 > 0.
-- child 2 zh: 同一结论，附加已由 2 ≤ x3 蕴含的冗余条件。
-- child 2 en: Same conclusion, plus a redundant condition already implied by 2 ≤ x3.

theorem Conjectures.Cuts.Cut2bb2ca65b889c9d2546cbc7b
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℝ), (2 : ℝ) ≤ x3 → have x5 : ℝ := Real.log x3 ^ (2 : ℕ); have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊; x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ 0 < x2))
    (h₂ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℝ), (2 : ℝ) ≤ x3 → have x5 : ℝ := Real.log x3 ^ (2 : ℕ); have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊; x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ 2 ≤ x3)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℝ), (2 : ℝ) ≤ x3 → have x5 : ℝ := Real.log x3 ^ (2 : ℕ); have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊; x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7) := by
  obtain ⟨c, hc, h⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro x hx
  exact (h x hx).1
