import Mathlib

-- child 1 zh: 左端非正的退化分支，此时右端为正，界自动成立。
-- child 2 zh: 左端为正的核心分支。

theorem Conjectures.Cuts.Cut58d78f98f667dc53b65634f2
    (h₁ : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := x4 / (8 : ℕ);     have x6 : ℕ := (2 : ℕ) ^ (((7 : ℕ) * x2 + (11 : ℕ)) / (12 : ℕ));     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℕ → ℝ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.range x5, x7 ((4 : ℕ) * x5 + x9) * x7 ((4 : ℕ) * x5 - x9 + x8);     (∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ)) ≤ 0 → ∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ) ≤ ↑x6 * ↑x4 / (64 : ℝ))
    (h₂ : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := x4 / (8 : ℕ);     have x6 : ℕ := (2 : ℕ) ^ (((7 : ℕ) * x2 + (11 : ℕ)) / (12 : ℕ));     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℕ → ℝ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.range x5, x7 ((4 : ℕ) * x5 + x9) * x7 ((4 : ℕ) * x5 - x9 + x8);     0 < (∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ)) → ∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ) ≤ ↑x6 * ↑x4 / (64 : ℝ)) :
    (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := x4 / (8 : ℕ);     have x6 : ℕ := (2 : ℕ) ^ (((7 : ℕ) * x2 + (11 : ℕ)) / (12 : ℕ));     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℕ → ℝ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.range x5, x7 ((4 : ℕ) * x5 + x9) * x7 ((4 : ℕ) * x5 - x9 + x8);     ∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ) ≤ ↑x6 * ↑x4 / (64 : ℝ)) := by
  obtain ⟨n1, h1'⟩ := h₁
  obtain ⟨n2, h2'⟩ := h₂
  refine ⟨max n1 n2, ?_⟩
  intro x2 hx2 x4 x5 x6 x7 x8
  by_cases h : (∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ)) ≤ 0
  · exact h1' x2 (le_trans (le_max_left _ _) hx2) h
  · have hpos : 0 < (∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ)) := lt_of_not_ge h
    exact h2' x2 (le_trans (le_max_right _ _) hx2) hpos
