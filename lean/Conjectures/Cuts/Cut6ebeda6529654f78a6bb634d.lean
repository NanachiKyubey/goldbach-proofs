import Mathlib

-- child 1 zh: 三次多项式（deg = 3）情形：碰撞计数以 |A|^4 为界。
-- child 1 en: The cubic case (deg = 3): collision count bounded by |A|^4.
-- child 2 zh: 非三次（deg ≠ 3）情形：碰撞计数以 |A|^3 为界。
-- child 2 en: The non-cubic case (deg ≠ 3): collision count bounded by |A|^3.
theorem Conjectures.Cuts.Cut6ebeda6529654f78a6bb634d
    (h₁ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (4 : ℕ)))
    (h₂ : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (3 : ℕ)))
    : (∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1; ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))) := by
  intro x1 hdeg x3 hx3 hx3le
  by_cases h : x1.natDegree = 3
  · have hc := h₁ x1 hdeg h x3 hx3 hx3le
    simpa [h] using hc
  · have hc := h₂ x1 hdeg h x3 hx3 hx3le
    simpa [h] using hc
