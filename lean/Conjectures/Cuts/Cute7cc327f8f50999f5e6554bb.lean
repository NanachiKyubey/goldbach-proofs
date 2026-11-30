import Mathlib

-- child 1 zh: 小目标段（x2 ≤ 10^6）：无零点假设下，x2 落在 [100, 10^6] 内的算术级数 von Mangoldt 和误差界。
-- child 1 en: Small target range (x2 <= 10^6): under the zero free hypothesis, the bound for the von Mangoldt sum over an arithmetic progression for x2 in [100, 10^6].
-- child 2 zh: 大目标段（10^6 < x2 ≤ 10^8）：无零点假设下，x2 落在 (10^6, 10^8] 内的同一误差界。
-- child 2 en: Large target range (10^6 < x2 <= 10^8): under the zero free hypothesis, the same bound for x2 in (10^6, 10^8].
--
-- The cut is on the size of the target x2, not on the character: the odd case chi(-1) = -1
-- is already what this lemma freezes. The two pieces keep the same counting sum and the
-- same bound, and one case split on x2 <= 10^6 recombines them. The decomposition already
-- on this route splits by the parity of the character, so this one is on a different axis.

theorem Conjectures.Cuts.Cute7cc327f8f50999f5e6554bb
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (6 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → x5.Odd → ‖∑ x13 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x13) * x5 ↑x13‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → (10 : ℝ) ^ (6 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → x5.Odd → ‖∑ x13 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x13) * x5 ↑x13‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → x5.Odd → ‖∑ x13 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x13) * x5 ↑x13‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3) := by
  intro hA
  intro x2 x3 x4 x5 h100 h8 h3 hs hpr hne hod
  by_cases hsp : x2 ≤ (10 : ℝ) ^ (6 : ℕ)
  · exact @h₁ hA x2 x3 x4 x5 h100 hsp h3 hs hpr hne hod
  · exact @h₂ hA x2 x3 x4 x5 h100 (lt_of_not_ge hsp) h8 h3 hs hpr hne hod
