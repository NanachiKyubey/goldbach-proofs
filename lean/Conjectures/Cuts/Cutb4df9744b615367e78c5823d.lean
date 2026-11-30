import Mathlib

-- child 1 zh: 同一结论，仅限 x3 ≤ (1000000 : ℕ) 的有限分支。
-- child 1 en: The same bound restricted to the finite branch x3 <= (1000000 : ℕ).
-- child 2 zh: 同一结论，仅限 x3 > (1000000 : ℕ) 的分支。
-- child 2 en: The same bound restricted to the branch x3 > (1000000 : ℕ).

theorem Conjectures.Cuts.Cutb4df9744b615367e78c5823d
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2, x3 ≤ (1000000 : ℕ) → have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     (8951 : ℝ) * ↑x5 / (80000 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, ∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2, (1000000 : ℕ) < x3 → have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     (8951 : ℝ) * ↑x5 / (80000 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, ∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     (8951 : ℝ) * ↑x5 / (80000 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, ∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12) := by
  dsimp only
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂⟩ := h₂
  refine ⟨max b₁ b₂, ?_⟩
  intro x3 hx
  by_cases hle : x3 ≤ (1000000 : ℕ)
  · exact hb₁ x3 (le_trans (le_max_left _ _) hx) hle
  · exact hb₂ x3 (le_trans (le_max_right _ _) hx) (not_le.mp hle)
