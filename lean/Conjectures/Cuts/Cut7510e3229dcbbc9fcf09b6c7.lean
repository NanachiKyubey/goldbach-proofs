import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient

/-
child 1 zh: 有限段：对 64 以上的偶数 n 且 n ≤ 10^12，四分之一根层的筛法存活数不低于主项差（除以 16）。
child 1 en: Finite range: for even n ≥ 64 with n ≤ 10^12 the survivors at the quarter-root level are at least the main-term difference over 16.
child 2 zh: 渐近段：对 64 以上的偶数 n 且 n > 10^12，同样的四分之一根层存活数下界成立。
child 2 en: Asymptotic range: for even n ≥ 64 with n > 10^12 the same quarter-root level survivor bound holds.
-/

theorem Conjectures.Cuts.Cut7510e3229dcbbc9fcf09b6c7
    (h₁ : ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ 10 ^ 12 →
      (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ))
    (h₂ : ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → 10 ^ 12 < x2 →
      (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ))
    :
    (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ)) := by
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  refine ⟨max x₁ x₂, ?_⟩
  refine ⟨le_trans hx₁.1 (le_max_left _ _), ?_⟩
  intro x2 hx2 hev
  by_cases h : x2 ≤ 10 ^ 12
  · exact hx₁.2 x2 (le_trans (le_max_left _ _) hx2) hev h
  · exact hx₂.2 x2 (le_trans (le_max_right _ _) hx2) hev (by omega)
