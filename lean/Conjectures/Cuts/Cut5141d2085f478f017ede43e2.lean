import Mathlib

/-!
Bridge for L-goldbach-cut-492bd3e83eb9218b5d49eebd.

The frozen statement bounds the sum over all Dirichlet characters of the twisted von Mangoldt
sum.  The bridge splits that character sum into the principal character and the rest, asks for
half of the frozen bound on each part, and adds the two sums.
-/

-- child 1 zh: 主特征那一项的贡献不超过冻结界的一半。
-- child 1 en: The principal character contributes at most half the frozen bound.

-- child 2 zh: 其余特征之和同样不超过冻结界的一半。
-- child 2 en: The remaining characters contribute at most half the frozen bound.

theorem Conjectures.Cuts.Cut5141d2085f478f017ede43e2
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3], (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → ∑ x8 ∈ (Finset.univ.filter (fun x8 : DirichletCharacter ℂ x3 => x8 = 1)), ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) : ℂ) * (x8 : ZMod x3 → ℂ) (↑x9 : ZMod x3) - (↑x2 : ℂ) / (↑x3.totient : ℂ) * ∑ x9 : ZMod x3, (x8 : ZMod x3 → ℂ) x9‖ ≤ (1 / 2 : ℝ) * (↑x3.totient : ℝ) * (√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ))))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3], (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → ∑ x8 ∈ (Finset.univ.filter (fun x8 : DirichletCharacter ℂ x3 => ¬ (x8 = 1))), ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) : ℂ) * (x8 : ZMod x3 → ℂ) (↑x9 : ZMod x3) - (↑x2 : ℂ) / (↑x3.totient : ℂ) * ∑ x9 : ZMod x3, (x8 : ZMod x3 → ℂ) x9‖ ≤ (1 / 2 : ℝ) * (↑x3.totient : ℝ) * (√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ)))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3], (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → ∑ x8 : DirichletCharacter ℂ x3, ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) : ℂ) * (x8 : ZMod x3 → ℂ) (↑x9 : ZMod x3) - (↑x2 : ℂ) / (↑x3.totient : ℂ) * ∑ x9 : ZMod x3, (x8 : ZMod x3 → ℂ) x9‖ ≤ (↑x3.totient : ℝ) * (√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ)))) := by
  intro hGRH x2 x3 hne h100 h3 hsqrt
  haveI : NeZero x3 := hne
  have b1 := h₁ hGRH x2 x3 h100 h3 hsqrt
  have b2 := h₂ hGRH x2 x3 h100 h3 hsqrt
  have hsum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (DirichletCharacter ℂ x3))) (f := fun x8 : DirichletCharacter ℂ x3 => ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) : ℂ) * (x8 : ZMod x3 → ℂ) (↑x9 : ZMod x3) - (↑x2 : ℂ) / (↑x3.totient : ℂ) * ∑ x9 : ZMod x3, (x8 : ZMod x3 → ℂ) x9‖) (p := fun x8 : DirichletCharacter ℂ x3 => x8 = 1)
  rw [← hsum]
  linarith
