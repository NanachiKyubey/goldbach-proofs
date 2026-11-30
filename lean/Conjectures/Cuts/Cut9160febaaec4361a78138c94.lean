import Mathlib

-- child 1 zh: 在阈值到 10^12 的有限区间上，该单侧亏损估计成立（有限段核验）。
-- child 1 en: The one-sided loss bound holds on the finite range N0 <= k <= 10^12.
-- child 2 zh: 在 k >= 10^12 的尾段上，同一条单侧亏损估计成立。
-- child 2 en: The same one-sided loss bound holds on the tail k >= 10^12.

theorem Conjectures.Cuts.Cut9160febaaec4361a78138c94
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2, x3 ≤ (10 : ℕ) ^ (12 : ℕ) →     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (128 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, (∑ x12 ∈ Finset.range x6, ∑ x13 ∈ Finset.range x6, if x13 ≤ x12 then (0 : ℝ) else (x9 x11 x12 - x9 x11 x13) * (x10 x11 x12 - x10 x11 x13)) / ((2 : ℝ) * ↑x6))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2, (10 : ℕ) ^ (12 : ℕ) ≤ x3 →     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (128 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, (∑ x12 ∈ Finset.range x6, ∑ x13 ∈ Finset.range x6, if x13 ≤ x12 then (0 : ℝ) else (x9 x11 x12 - x9 x11 x13) * (x10 x11 x12 - x10 x11 x13)) / ((2 : ℝ) * ↑x6)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (128 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, (∑ x12 ∈ Finset.range x6, ∑ x13 ∈ Finset.range x6, if x13 ≤ x12 then (0 : ℝ) else (x9 x11 x12 - x9 x11 x13) * (x10 x11 x12 - x10 x11 x13)) / ((2 : ℝ) * ↑x6)) := by
  obtain ⟨N1, hN1⟩ := h₁
  obtain ⟨N2, hN2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x hx
  by_cases h : x ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact hN1 x (le_trans (le_max_left N1 N2) hx) h
  · exact hN2 x (le_trans (le_max_right N1 N2) hx) (le_of_lt (lt_of_not_ge h))
