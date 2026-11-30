import Mathlib

-- child 1 zh: 只对实指数 x3 不超过二分之一的范围给出同样的三元组碰撞计数上界。
-- child 1 en: The same triple-collision counting bound, restricted to real exponents x3 at most one half.
-- child 2 zh: 只对实指数 x3 超过二分之一的范围给出同样的三元组碰撞计数上界。
-- child 2 en: The same triple-collision counting bound, restricted to real exponents x3 above one half.

theorem Conjectures.Cuts.Cutcb0ff348fb15cf30cf1f359b
  (h₁ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → x3 ≤ (1 : ℝ) / (2 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))
  (h₂ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ¬ (x3 ≤ (1 : ℝ) / (2 : ℝ)) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) :
  (∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x1 hdeg x3 hx3 hx3le
  by_cases h : x3 ≤ (1 : ℝ) / (2 : ℝ)
  · exact h₁ x1 hdeg x3 hx3 hx3le h
  · exact h₂ x1 hdeg x3 hx3 hx3le h
