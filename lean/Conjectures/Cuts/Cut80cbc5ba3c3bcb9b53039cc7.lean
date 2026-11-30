import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 zh: 三次情形: 当多项式次数恰为 3 时, 无共享指标的四元组多项式等和碰撞数满足 |A|^5 界。
-- child 1 en: The cubic case: when the polynomial has degree exactly 3, the disjoint-index quadruple polynomial collision count satisfies the exponent 5 bound.
-- child 2 zh: 高次情形: 当多项式次数至少为 4 时, 同一碰撞数满足 |A|^4 界。
-- child 2 en: The higher-degree case: when the polynomial has degree at least 4, the same collision count satisfies the exponent 4 bound.

theorem Conjectures.Cuts.Cut80cbc5ba3c3bcb9b53039cc7
    (hDeg3 : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ))
    (hDeg4 : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) < x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  classical
  intro P hP ε hε
  by_cases hdeg : P.natDegree = (3 : ℕ)
  · obtain ⟨C1, hC1, b1⟩ := hDeg3 P hdeg ε hε
    refine ⟨C1, hC1, ?_⟩
    intro M hM A hA
    dsimp only
    have hb := b1 M hM A hA
    dsimp only at hb
    simpa [hdeg] using hb
  · have hdeg4 : (3 : ℕ) < P.natDegree := lt_of_le_of_ne hP (Ne.symm hdeg)
    obtain ⟨C2, hC2, b2⟩ := hDeg4 P hdeg4 ε hε
    refine ⟨C2, hC2, ?_⟩
    intro M hM A hA
    dsimp only
    have hb := b2 M hM A hA
    dsimp only at hb
    simpa [hdeg] using hb
