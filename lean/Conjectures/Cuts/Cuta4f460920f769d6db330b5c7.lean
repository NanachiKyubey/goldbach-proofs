import Mathlib

-- child 1 zh: 中段 1000 < x2 ≤ 10^6 上存在局部阈值使结论成立。
-- child 1 en: On the bounded range 1000 < x2 <= 10^6 there is a local threshold making the claim hold.
-- child 2 zh: 尾部 x2 > 10^6 上存在局部阈值使结论成立。
-- child 2 en: On the tail x2 > 10^6 there is a local threshold making the claim hold.

theorem Conjectures.Cuts.Cuta4f460920f769d6db330b5c7
    (h1 : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000 : ℕ) < x2 → Even x2 → x2 ≤ (10 : ℕ) ^ (6 : ℕ) → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card ∧ x1 ≤ x2)
    (h2 : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (10 : ℕ) ^ (6 : ℕ) < x2 → Even x2 → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card ∧ x1 ≤ x2) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000 : ℕ) < x2 → Even x2 → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card ∧ x1 ≤ x2) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨max a b, ?_⟩
  intro x2 hx2 h1000 hEven
  by_cases hcut : x2 ≤ (10 : ℕ) ^ (6 : ℕ)
  · exact ⟨(ha x2 (le_trans (le_max_left a b) hx2) h1000 hEven hcut).1, hx2⟩
  · exact ⟨(hb x2 (le_trans (le_max_right a b) hx2) (lt_of_not_ge hcut) hEven).1, hx2⟩
