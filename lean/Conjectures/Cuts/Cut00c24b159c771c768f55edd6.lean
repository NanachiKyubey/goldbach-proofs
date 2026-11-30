import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-- The exponent is fixed at 1/2; the tail is split at 1000000. -/
theorem Conjectures.Cuts.Cut00c24b159c771c768f55edd6
    (h1 : let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x6 : ℕ), ∀ x7 ≥ x6, x7 ≤ 1000000 → ∑ x9 ∈ x4 x7, Max.max (0 : ℝ) (√↑x7 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x7 ^ ((1 : ℝ) - 1 / 2) * ↑x7)
    (h2 : let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x6 : ℕ), ∀ x7 ≥ x6, ¬ x7 ≤ 1000000 → ∑ x9 ∈ x4 x7, Max.max (0 : ℝ) (√↑x7 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x7 ^ ((1 : ℝ) - 1 / 2) * ↑x7)
    : let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ x5 < (1 : ℝ) ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∑ x9 ∈ x4 x7, Max.max (0 : ℝ) (√↑x7 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x7 ^ ((1 : ℝ) - x5) * ↑x7 := by
  intro x1 x2 x3 x4
  obtain ⟨x6, h6⟩ := h1
  obtain ⟨y6, g6⟩ := h2
  refine ⟨(1/2 : ℝ), by norm_num, by norm_num, max x6 y6, fun n hn => ?_⟩
  have e1 : x6 ≤ n := le_trans (le_max_left _ _) hn
  have e2 : y6 ≤ n := le_trans (le_max_right _ _) hn
  by_cases h : n ≤ 1000000
  · exact h6 n e1 h
  · exact g6 n e2 h
