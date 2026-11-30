import Mathlib
import Conjectures.Goldbach.FiniteWeightedSieveRemoveUnit
import Conjectures.Goldbach.FiniteWeightedSieveFactorCap

/-! Cut of `L-goldbach-cut-1360f41c3e4915140a2214f1` by bisecting the finite range.

child 1 zh: x3 ≤ 5·10^18。
child 1 en: x3 <= 5*10^18.
child 2 zh: 5·10^18 < x3 ≤ 10^19。
child 2 en: 5*10^18 < x3 <= 10^19.
-/

theorem Conjectures.Cuts.Cutcb0671997925546724cff070
    (h1 : have x1 : ℕ → ℕ → ℕ → ℤ := fun (x1 x2 x3 : ℕ) =>   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x1 x2);   (2 : ℤ) - ↑{x5 ∈ x4 | x5 ∣ x3}.card - ↑{x5 ∈ x4 | x5 ^ (2 : ℕ) ∣ x3}.card; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅}; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → x3 ≤ (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → ∃ (x8 : ℕ) (x9 : ℕ), (2 : ℕ) < x8 ∧ x8 < x9 ∧ x3 ≤ x9 ^ (3 : ℕ) ∧ x3 ≤ x8 * x9 ^ (2 : ℕ) ∧ (0 : ℤ) < ∑ x10 ∈ x2 x3 x8 with (2 : ℕ) ≤ x3 - x10, x1 x8 x9 (x3 - x10))
    (h2 : have x1 : ℕ → ℕ → ℕ → ℤ := fun (x1 x2 x3 : ℕ) =>   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x1 x2);   (2 : ℤ) - ↑{x5 ∈ x4 | x5 ∣ x3}.card - ↑{x5 ∈ x4 | x5 ^ (2 : ℕ) ∣ x3}.card; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅}; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x3 → ∃ (x8 : ℕ) (x9 : ℕ), (2 : ℕ) < x8 ∧ x8 < x9 ∧ x3 ≤ x9 ^ (3 : ℕ) ∧ x3 ≤ x8 * x9 ^ (2 : ℕ) ∧ (0 : ℤ) < ∑ x10 ∈ x2 x3 x8 with (2 : ℕ) ≤ x3 - x10, x1 x8 x9 (x3 - x10)) :
    (have x1 : ℕ → ℕ → ℕ → ℤ := fun (x1 x2 x3 : ℕ) =>   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x1 x2);   (2 : ℤ) - ↑{x5 ∈ x4 | x5 ∣ x3}.card - ↑{x5 ∈ x4 | x5 ^ (2 : ℕ) ∣ x3}.card; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x4 ∧ ¬x4 ∣ x2 ∧ {x5 ∈ Finset.Ico (2 : ℕ) x3 | Nat.Prime x5 ∧ x5 ∣ x2 - x4} = ∅}; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → ∃ (x8 : ℕ) (x9 : ℕ), (2 : ℕ) < x8 ∧ x8 < x9 ∧ x3 ≤ x9 ^ (3 : ℕ) ∧ x3 ≤ x8 * x9 ^ (2 : ℕ) ∧ (0 : ℤ) < ∑ x10 ∈ x2 x3 x8 with (2 : ℕ) ≤ x3 - x10, x1 x8 x9 (x3 - x10)) := by
  dsimp only [] at h1 h2 ⊢
  intro n ha hb hc hle
  by_cases h : n ≤ (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ)
  · exact h1 n ha hb hc hle h
  · exact h2 n ha hb hc hle (lt_of_not_ge h)
