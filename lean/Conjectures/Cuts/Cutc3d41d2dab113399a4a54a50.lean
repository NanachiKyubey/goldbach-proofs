import Mathlib

-- child 1 zh: 指数偏移不超过 1 的情形：模数恒为 1 时，坏值计数有 N^(3/4+ε) 量级的上界。
-- child 1 en: The case of exponent offset at most one: with the modulus fixed to one, the count of bad values is bounded by a constant times N to the power three quarters plus epsilon.
-- child 2 zh: 指数偏移大于 1 的情形，需要把 3/4 的幂节省换成带更大余量的估计。
-- child 2 en: The case of exponent offset greater than one, which needs an estimate with a larger margin than the three quarters power saving.

theorem Conjectures.Cuts.Cutc3d41d2dab113399a4a54a50
  (h₁ : by
    classical
    exact ∀ (x1 : Polynomial ℤ), x1.natDegree = (4 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ (x9 x10 x11 : ℕ), x9 = (1 : ℕ) → x10 < x9 → x11 < x9 → x10.Coprime x9 → x11.Coprime x9 → have x17 : ℕ → Prop := fun (x17 : ℕ) => have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17) x1; ↑x9 ∣ x18 - ↑x10 - ↑x11 ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ ↑x19 + ↑x20 = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11; ∀ [x18 : DecidablePred x17], ↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card ≤ x6 * ↑x7 ^ ((3 / 4 : ℝ) + x4))
  (h₂ : by
    classical
    exact ∀ (x1 : Polynomial ℤ), x1.natDegree = (4 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → (1 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ (x9 x10 x11 : ℕ), x9 = (1 : ℕ) → x10 < x9 → x11 < x9 → x10.Coprime x9 → x11.Coprime x9 → have x17 : ℕ → Prop := fun (x17 : ℕ) => have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17) x1; ↑x9 ∣ x18 - ↑x10 - ↑x11 ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ ↑x19 + ↑x20 = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11; ∀ [x18 : DecidablePred x17], ↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card ≤ x6 * ↑x7 ^ ((3 / 4 : ℝ) + x4)) :
  (by
    classical
    exact ∀ (x1 : Polynomial ℤ), x1.natDegree = (4 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ (x9 x10 x11 : ℕ), x9 = (1 : ℕ) → x10 < x9 → x11 < x9 → x10.Coprime x9 → x11.Coprime x9 → have x17 : ℕ → Prop := fun (x17 : ℕ) => have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17) x1; ↑x9 ∣ x18 - ↑x10 - ↑x11 ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ ↑x19 + ↑x20 = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11; ∀ [x18 : DecidablePred x17], ↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card ≤ x6 * ↑x7 ^ ((3 / 4 : ℝ) + x4)) := by
  classical
  intro x1 hdeg hlc x4 hx4
  by_cases h : x4 ≤ (1 : ℝ)
  · exact h₁ x1 hdeg hlc x4 hx4 h
  · exact h₂ x1 hdeg hlc x4 hx4 (by linarith)
