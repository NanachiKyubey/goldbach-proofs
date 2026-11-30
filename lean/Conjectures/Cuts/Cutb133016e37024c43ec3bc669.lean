import Mathlib

-- child 1 zh: 三重点模板存在性：存在正参数，使对任意起点都能找到更大的边长与每列恰有三点的格点集。
-- child 1 en: Three-point template existence: a positive parameter exists such that past every start there is a larger side length with a grid set carrying exactly three points in each row.
-- child 2 zh: 横移权重上界：对满足网格与每列三点条件的点集，非竖直共线三元组的横移权重总和不超过 (27/16 减该参数) 乘以边长平方。
-- child 2 en: Horizontal-shift weight bound: for grid sets with three points per row, the total horizontal-shift weight of non-vertical collinear triples is at most (27/16 minus the parameter) times the side length squared.

theorem Conjectures.Cuts.Cutb133016e37024c43ec3bc669
    (h₁ : ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)))
    (h₂ : ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x7 : ℕ) (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) → (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) → (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7)) : (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7) := by
  obtain ⟨eps, heps, hall⟩ := h₁
  refine ⟨eps, heps, ?_⟩
  intro B
  obtain ⟨n, hn, S, hA, hB⟩ := hall B
  exact ⟨n, hn, S, hA, hB, h₂ eps heps n S hA hB⟩
