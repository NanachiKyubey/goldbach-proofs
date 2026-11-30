import Mathlib

/-! Cut of `L-goldbach-cut-7e07b37901f8cfb12fa6bb45` into an initial segment and a tail.

child 1 zh: 初段 n ≤ 10^12（无阈值）。
child 1 en: Initial segment n <= 10^12 (no threshold).
child 2 zh: 尾段 n > 10^12（保留阈值）。
child 2 en: Tail n > 10^12 (threshold retained).
-/

theorem Conjectures.Cuts.Cut1908973b8efcfefc1b8cf9fc
    (h1 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∀ x5, x5 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x5 → x5.sqrt * (x2 x5).card < (4 : ℕ) * ∑ x8 ∈ x2 x5, x3 x5 (x5 - (2 : ℕ) ^ x8))
    (h2 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, (10 : ℕ) ^ (12 : ℕ) < x5 → Even x5 → x5.sqrt * (x2 x5).card < (4 : ℕ) * ∑ x8 ∈ x2 x5, x3 x5 (x5 - (2 : ℕ) ^ x8)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → x5.sqrt * (x2 x5).card < (4 : ℕ) * ∑ x8 ∈ x2 x5, x3 x5 (x5 - (2 : ℕ) ^ x8)) := by
  dsimp only [] at h1 h2 ⊢
  obtain ⟨N, H⟩ := h2
  refine ⟨max N ((10 : ℕ) ^ (12 : ℕ)), ?_⟩
  intro n hn he
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h1 n h he
  · push_neg at h
    exact H n (le_trans (le_max_left _ _) hn) h he
