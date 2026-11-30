import Mathlib

-- child 1 zh: 同一结论，仅限 x2 ≤ 1000000 的有限分支。
-- child 1 en: The same bound restricted to the finite branch x2 <= 1000000.
-- child 2 zh: 同一结论，仅限 x2 > 1000000 的分支。
-- child 2 en: The same bound restricted to the branch x2 > 1000000.

theorem Conjectures.Cuts.Cute534680bc56a83b3929aedf0
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (1000000 : ℕ) → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → (1000000 : ℕ) < x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro x2 hx2 hev
  by_cases hle : x2 ≤ (1000000 : ℕ)
  · exact ha x2 (le_trans (le_max_left _ _) hx2) hev hle
  · exact hb x2 (le_trans (le_max_right _ _) hx2) hev (not_le.mp hle)
