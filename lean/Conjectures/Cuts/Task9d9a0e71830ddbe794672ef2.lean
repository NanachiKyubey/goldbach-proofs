import Mathlib

theorem Conjectures.Cuts.Task9d9a0e71830ddbe794672ef2 :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (10 : ℕ) ^ (8 : ℕ) → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7)}.card}.card + {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 - x7)}.card}.card > {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card) := by
  refine ⟨(10 : ℕ) ^ (8 : ℕ) + 1, ?_⟩
  intro x2 hx1 _hev hxle
  omega
