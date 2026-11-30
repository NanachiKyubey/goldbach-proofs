import Mathlib
open Finset
open scoped BigOperators

/-- The assigned statement is false: for `x4 = 4` (indeed for every `x4 < 16`) the exponent set
`{k ∈ Icc 2 x4 | (2^k)^2 ≤ x4}` is empty, so both sides of the strict inequality are `0`. -/
theorem neg_Task4d983eacb986f70f3b600558 :
    ¬ (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∀ x4 ≤ (10 : ℕ) ^ (12 : ℕ), Even x4 → x4.sqrt * (x2 x4).card < (4 : ℕ) * ∑ x7 ∈ x2 x4, x3 x4 (x4 - (2 : ℕ) ^ x7)) := by
  intro h
  dsimp only at h
  have h4 := h 4 (by norm_num) (by decide)
  have hempty : {x3 ∈ Finset.Icc (2 : ℕ) 4 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ 4} = ∅ := by decide
  rw [hempty] at h4
  simp at h4

theorem Conjectures.Cuts.Refutea22079819782f31078ce5638 : ¬ (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∀ x4 ≤ (10 : ℕ) ^ (12 : ℕ), Even x4 → x4.sqrt * (x2 x4).card < (4 : ℕ) * ∑ x7 ∈ x2 x4, x3 x4 (x4 - (2 : ℕ) ^ x7)) := by
  first
  | exact neg_Task4d983eacb986f70f3b600558
