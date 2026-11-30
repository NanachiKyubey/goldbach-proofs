import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card

-- child 1 zh: 小范围：前置条件不变，对每个不超过 1 的 x3，结论的其余条件成立。
-- child 1 en: Small range: with the same leading hypotheses, for every x3 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：前置条件不变，对每个大于 1 的 x3，结论的其余条件成立。
-- child 2 en: Large range: with the same leading hypotheses, for every x3 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut50ce4f2e60aff01fef6dd224
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ), x3 ≤ (1 : ℝ) →       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ), (1 : ℝ) < x3 →       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro x1 hp1 x3
  by_cases hB : x3 ≤ (1 : ℝ)
  · exact h₁ x1 hp1 x3 hB
  · exact h₂ x1 hp1 x3 (by linarith)
