import Mathlib

-- child 1 zh: 偶数上界时，分母为三的坏偶数计数满足平方根界。
-- child 1 en: For even upper bounds the count of bad even multiples of three obeys the square-root bound.
-- child 2 zh: 奇数上界时同一边界成立。
-- child 2 en: For odd upper bounds the same square-root bound holds.

theorem Conjectures.Cuts.Cut23e10db43a908ef474c09e0e
    (h0 : have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (Even x5) → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ (3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ))
    (h2 : have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (Odd x5) → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ (3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ)) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => (4 : ℕ) ≤ x1 ∧ Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (↑{x7 : ℕ | x7 ∈ (↑(Finset.Ioc x5 ((2 : ℕ) * x5)) : Set ℕ) ∧ x1 x7 ∧ (3 : ℕ) ∣ x7}.ncard : ℝ) ≤ x2 * √(↑x5 : ℝ)) := by
  dsimp only at h0 h2 ⊢
  intro x2 hx2
  obtain ⟨N0, h0'⟩ := h0 x2 hx2
  obtain ⟨N2, h2'⟩ := h2 x2 hx2
  refine ⟨max N0 N2, ?_⟩
  intro x5 hx
  have hx0 : N0 ≤ x5 := le_trans (le_max_left _ _) hx
  have hx2' : N2 ≤ x5 := le_trans (le_max_right _ _) hx
  rcases Nat.even_or_odd x5 with hev | hodd
  · exact h0' x5 hx0 hev
  · exact h2' x5 hx2' hodd
