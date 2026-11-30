import Mathlib

-- child 1 zh: 只对偶数截断长度 x7 证明同样的计数上界。
-- child 1 en: The same counting bound, restricted to even cutoff lengths x7.
-- child 2 zh: 只对奇数截断长度 x7 证明同样的计数上界。
-- child 2 en: The same counting bound, restricted to odd cutoff lengths x7.

theorem Conjectures.Cuts.Cut18066cc98b780c0657172a8d
  (h₁ : by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 → x7 % (2 : ℕ) = (0 : ℕ) →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4))
  (h₂ : by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 → ¬ (x7 % (2 : ℕ) = (0 : ℕ)) →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4)) :
  (by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x1 hdeg hlc x4 hx4
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ x1 hdeg hlc x4 hx4
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ x1 hdeg hlc x4 hx4
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro x7 h7 h1000
  have hB : (0 : ℝ) ≤ (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by positivity
  intro inst
  by_cases h : x7 % (2 : ℕ) = (0 : ℕ)
  · exact le_trans (@h₁' x7 h7 h1000 h inst) (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hB)
  · exact le_trans (@h₂' x7 h7 h1000 h inst) (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hB)
