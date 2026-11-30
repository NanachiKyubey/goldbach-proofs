import Mathlib

-- Refutation: the cut turned the parent's existential epsilon into a universal one, so
-- epsilon = 2 makes the right-hand side negative while the left-hand side is a cast of a
-- natural-number sum.
theorem refutation :
  ¬ (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x7 : ℕ), (1000 : ℕ) < x7 → ∃ (x9 : ℕ), x7 < x9 ∧ ∃ (x10 : Finset (ℕ × ℕ)), (∀ x11 ∈ x10, x11.1 < x9 ∧ x11.2 < x9) ∧ (∀ x11 < x9, {x13 ∈ x10 | x13.1 = x11}.card = (3 : ℕ)) ∧ ↑(∑ x11 ∈ x4 x10 with ¬(x11.1.1.1 = x11.1.2.1 ∧ x11.1.2.1 = x11.2.1), x2 x9 x11.1.1 x11.1.2 x11.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x9 * ↑x9) := by
  intro h
  obtain ⟨n, hn, S, -, -, hW⟩ := h 2 (by norm_num) 1001 (by norm_num)
  have hW2 : (0 : ℝ) ≤ ((27 / 16 : ℝ) - 2) * (n : ℝ) * (n : ℝ) :=
    le_trans (Nat.cast_nonneg _) hW
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  nlinarith

theorem Conjectures.Cuts.Refute49e9d803d62c0e46e0ddda5b : ¬ (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x7 : ℕ), (1000 : ℕ) < x7 → ∃ (x9 : ℕ), x7 < x9 ∧ ∃ (x10 : Finset (ℕ × ℕ)), (∀ x11 ∈ x10, x11.1 < x9 ∧ x11.2 < x9) ∧ (∀ x11 < x9, {x13 ∈ x10 | x13.1 = x11}.card = (3 : ℕ)) ∧ ↑(∑ x11 ∈ x4 x10 with ¬(x11.1.1.1 = x11.1.2.1 ∧ x11.1.2.1 = x11.2.1), x2 x9 x11.1.1 x11.1.2 x11.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x9 * ↑x9) := by
  first
  | exact refutation
