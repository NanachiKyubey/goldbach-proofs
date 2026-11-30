import Mathlib

-- child 1 zh: 在 GRH 下证明算术级数 von Mangoldt 和误差的单侧上界。
-- child 1 en: Under GRH prove the upper one-sided error bound for the arithmetic-progression von Mangoldt sum.
-- child 2 zh: 在 GRH 下证明算术级数 von Mangoldt 和误差的单侧下界。
-- child 2 en: Under GRH prove the lower one-sided error bound for the arithmetic-progression von Mangoldt sum.

theorem Conjectures.Cuts.Cut12a200a469f34b402d4f665e
    (hUpper : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a),
          ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ) ≤
          Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
            Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)))
    (hLower : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
        -(Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
            Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))) ≤
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a),
            ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d → |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
  intro hGRH x d a hx hd ha
  exact abs_le.mpr ⟨hLower hGRH x d a hx hd ha, hUpper hGRH x d a hx hd ha⟩
