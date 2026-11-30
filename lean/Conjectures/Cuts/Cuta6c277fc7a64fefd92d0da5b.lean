import Mathlib

-- child 1 zh: 覆盖性（解析输入）：对每个充分大的偶数 n，每个可容许移位 e（2 ≤ e，2^(2e) ≤ n）都使 n − 2^e 或 n + 2 − 2^e 为两素数之和。
-- child 1 en: Coverage (analytic input): for every sufficiently large even n, every admissible shift e makes n − 2^e or n + 2 − 2^e a sum of two primes.
-- child 2 zh: 共享指数（解析输入）：对每个充分大的偶数 n，存在一个可容许移位 e 使 n − 2^e 与 n + 2 − 2^e 同时为两素数之和。
-- child 2 en: Shared exponent (analytic input): for every sufficiently large even n, some admissible shift e makes both n − 2^e and n + 2 − 2^e a sum of two primes.

theorem Conjectures.Cuts.Cuta6c277fc7a64fefd92d0da5b
    (h₁ : by
      classical
      let E := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n}
      let A := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n - (2 : ℕ) ^ x5 - x6)}.card}
      let B := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}
      exact ∃ x1 : ℕ, ∀ n : ℕ, x1 ≤ n → Even n → E n ⊆ A n ∪ B n)
    (h₂ : by
      classical
      let E := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n}
      let A := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n - (2 : ℕ) ^ x5 - x6)}.card}
      let B := fun n : ℕ => {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}
      exact ∃ x1 : ℕ, ∀ n : ℕ, x1 ≤ n → Even n → (A n ∩ B n).Nonempty) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) := by
  classical
  obtain ⟨X₁, hcov⟩ := h₁
  obtain ⟨X₂, hsh⟩ := h₂
  refine ⟨max X₁ X₂, ?_⟩
  intro n hn hEven
  let E : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n}
  let A : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n - (2 : ℕ) ^ x5 - x6)}.card}
  let B : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) n | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ n ∧ (0 : ℕ) < {x6 ∈ Finset.range (n + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (n + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}
  have hcov' : E ⊆ A ∪ B := by
    simpa [E, A, B] using (hcov n (le_trans (le_max_left X₁ X₂) hn) hEven)
  have hsh' : (A ∩ B).Nonempty := by
    simpa [A, B] using (hsh n (le_trans (le_max_right X₁ X₂) hn) hEven)
  have hcard : A.card + B.card = (A ∪ B).card + (A ∩ B).card :=
    (Finset.card_union_add_card_inter A B).symm
  have hleE : E.card ≤ (A ∪ B).card := Finset.card_le_card hcov'
  have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr hsh'
  have hmain : E.card < A.card + B.card := by
    rw [hcard]
    omega
  change E.card < A.card + B.card
  exact hmain
