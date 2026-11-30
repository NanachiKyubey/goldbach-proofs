import Mathlib

-- child 1 zh: 只对偶数截断长度 x7 给出同样的三元组碰撞计数上界。
-- child 1 en: The same triple-collision counting bound, restricted to even truncation lengths x7.
-- child 2 zh: 只对奇数截断长度 x7 给出同样的三元组碰撞计数上界。
-- child 2 en: The same triple-collision counting bound, restricted to odd truncation lengths x7.

theorem Conjectures.Cuts.Cut11362aa139868fccd1a6f535
  (h₁ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))
  (h₂ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) ≠ (0 : ℕ) → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) :
  (∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x1 hdeg x3 hx3 hx3le
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ x1 hdeg x3 hx3 hx3le
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ x1 hdeg x3 hx3 hx3le
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro x7 hx7 x9 hx9
  have hnn : (0 : ℝ) ≤ (↑x9.card : ℝ) ^ (if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by positivity
  have hstepA : C₁ * (↑x7 : ℝ) ^ x3 ≤ max C₁ C₂ * (↑x7 : ℝ) ^ x3 :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)
  have hstepB : C₂ * (↑x7 : ℝ) ^ x3 ≤ max C₁ C₂ * (↑x7 : ℝ) ^ x3 :=
    mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)
  by_cases h : x7 % (2 : ℕ) = (0 : ℕ)
  · exact le_trans (h₁' x7 hx7 h x9 hx9) (mul_le_mul_of_nonneg_right hstepA hnn)
  · exact le_trans (h₂' x7 hx7 h x9 hx9) (mul_le_mul_of_nonneg_right hstepB hnn)
