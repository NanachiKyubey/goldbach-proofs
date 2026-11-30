import Mathlib

-- child 1 zh: 列数不超过 301 尺度减一档时，单列多数值即可给出近单色矩形。
-- child 1 en: When the column count is at most the 301-scale minus one, one majority column suffices.
-- child 2 zh: 列数超过该档时，剩余核心。
-- child 2 en: The remaining core above that scale.

theorem Conjectures.Cuts.Cut8ca9f87ca0e6671a891630a5
    (h₁ : ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),
      (0 : ℕ) < x1 → (0 : ℕ) < x2 →
      (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) →
      (1 : ℕ) ≤ x3.rank →
      x3.rank ^ (2 : ℕ) < (Set.range x3).ncard →
      x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) <
        (↑(Set.range x3).ncard : ℝ) →
      (have x11 : ℝ := (∑ x11 : Fin x1, ∑ x12 : Fin x2, x3 x11 x12) / ((↑x1 : ℝ) * (↑x2 : ℝ));
        (1 : ℝ) / ((4 : ℝ) * ((↑x3.rank : ℝ) + (1 : ℝ))) < x11) →
      (have x12 : ℝ := (∑ x12 : Fin x1, ∑ x13 : Fin x2, x3 x12 x13) / ((↑x1 : ℝ) * (↑x2 : ℝ));
        x12 ≤ (1 / 2 : ℝ)) →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑x2 : ℝ) →
      (↑x2 : ℝ) ≤ Real.rpow (2 : ℝ) ((301 : ℝ) * ((↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) →
      ∃ (x14 : Finset (Fin x1)) (x15 : Finset (Fin x2)) (x16 : ℝ),
        (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧
        (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x17 ∈ x14.product x15 | x3 x17.1 x17.2 ≠ x16}.card ≤
          x14.card * x15.card ∧
        (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) *
          Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),
      (0 : ℕ) < x1 → (0 : ℕ) < x2 →
      (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) →
      (1 : ℕ) ≤ x3.rank →
      x3.rank ^ (2 : ℕ) < (Set.range x3).ncard →
      x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) <
        (↑(Set.range x3).ncard : ℝ) →
      (have x11 : ℝ := (∑ x11 : Fin x1, ∑ x12 : Fin x2, x3 x11 x12) / ((↑x1 : ℝ) * (↑x2 : ℝ));
        (1 : ℝ) / ((4 : ℝ) * ((↑x3.rank : ℝ) + (1 : ℝ))) < x11) →
      (have x12 : ℝ := (∑ x12 : Fin x1, ∑ x13 : Fin x2, x3 x12 x13) / ((↑x1 : ℝ) * (↑x2 : ℝ));
        x12 ≤ (1 / 2 : ℝ)) →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑x2 : ℝ) →
      Real.rpow (2 : ℝ) ((301 : ℝ) * ((↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) < (↑x2 : ℝ) →
      ∃ (x14 : Finset (Fin x1)) (x15 : Finset (Fin x2)) (x16 : ℝ),
        (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧
        (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x17 ∈ x14.product x15 | x3 x17.1 x17.2 ≠ x16}.card ≤
          x14.card * x15.card ∧
        (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) *
          Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (0 : ℕ) < x1 →     (0 : ℕ) < x2 →       (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) →         (1 : ℕ) ≤ x3.rank →           x3.rank ^ (2 : ℕ) < (Set.range x3).ncard →             x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard →               Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) →                 (have x11 : ℝ := (∑ x11 : Fin x1, ∑ x12 : Fin x2, x3 x11 x12) / ((↑x1 : ℝ) * (↑x2 : ℝ));                   (1 : ℝ) / ((4 : ℝ) * ((↑x3.rank : ℝ) + (1 : ℝ))) < x11) →                   (have x12 : ℝ := (∑ x12 : Fin x1, ∑ x13 : Fin x2, x3 x12 x13) / ((↑x1 : ℝ) * (↑x2 : ℝ));                     x12 ≤ (1 / 2 : ℝ)) →                     Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑x2 : ℝ) → ∃ (x14 : Finset (Fin x1)) (x15 : Finset (Fin x2)) (x16 : ℝ), (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x17 ∈ x14.product x15 | x3 x17.1 x17.2 ≠ x16}.card ≤ x14.card * x15.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig hlo hmid hlarge
  by_cases hsmall : (↑x2 : ℝ) ≤
      Real.rpow (2 : ℝ) ((301 : ℝ) * ((↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1)
  · exact h₁ x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig hlo hmid hlarge hsmall
  · exact h₂ x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig hlo hmid hlarge (lt_of_not_ge hsmall)
