import Mathlib

/-!
Cut of `L-goldbach-cut-e8adb89f4468359842476472`.

The unpublished Grenie--Molteni bound for a non-principal character mod `d` splits along the
relative size of the modulus and the truncation point:

* child 1 covers the range `sqrt y <= d`, where the modulus is at least the square root of the
  truncation point;
* child 2 covers the complementary range `d < sqrt y`, which is the genuinely analytic core.

The two ranges are disjoint and exhaustive, so a proof of each gives the frozen statement.
-/

-- child 1 zh: 在 GRH 下，对 73.2 ≤ y、模数 3 ≤ d 且 √y ≤ d、非主特征 χ mod d，扭曲 von Mangoldt 和的范数不超过 √y(log²y/(8π) + log d·log y/(2π) + 3/4·log y + 1/2·log d)。
-- child 1 en: Under GRH, for 73.2 <= y, modulus 3 <= d with sqrt y <= d, and a non-principal character chi mod d, the twisted von Mangoldt sum is bounded by the standard budget.
-- child 2 zh: 在 GRH 下，对 73.2 ≤ y、模数 3 ≤ d 且 d < √y、非主特征 χ mod d，同一扭曲 von Mangoldt 和有上述上界（解析核心情形）。
-- child 2 en: Under GRH, for 73.2 <= y, modulus 3 <= d with d < sqrt y, and a non-principal character chi mod d, the same twisted von Mangoldt sum obeys the same bound (the analytic core).

theorem Conjectures.Cuts.Cut85fbddf59ba808911c589c64
    (hBig : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        73.2 ≤ x2 → (3 : ℕ) ≤ x3 → √x2 ≤ (↑x3 : ℝ) → x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hSmall : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        73.2 ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x d _ χ hy hd hχ
  by_cases h : √x ≤ (↑d : ℝ)
  · exact hBig hGRH x d χ hy hd h hχ
  · push_neg at h
    exact hSmall hGRH x d χ hy hd h hχ
