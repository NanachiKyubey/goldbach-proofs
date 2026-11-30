import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.GmPrimitiveEulerLoss

/-!
Child 2/3 of the cut `L-goldbach-cut-40482043f0505cde87efcf4a`.

Under GRH, the principal character `1 mod d` satisfies the Schoenfeld bound plus the
imprimitive loss `omega(d) * log x`.
-/

theorem Conjectures.Cuts.Task9a50f269b78fb9310b9e1f27 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3], 73.2 ≤ x2 → ‖∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x6) * (1 : DirichletCharacter ℂ x3) ↑x6 - ↑x2‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) + ↑x3.primeFactors.card * Real.log x2) := by
  intro hGRH x d _ hx
  have hmodOne : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
    simpa only [DirichletCharacter.LFunction_modOne_eq] using h
  have heuler := Conjectures.Goldbach.GmPrimitiveEulerLoss d 1
    (1 : DirichletCharacter ℂ d) (1 : DirichletCharacter ℂ 1) (one_dvd d)
    (by
      intro n hn
      have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).2 hn
      simp [MulChar.one_apply hu]) x (by linarith)
  have hschoenfeld := Conjectures.Goldbach.RhSchoenfeldPsi hmodOne x hx
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) =
      ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl]
    · rw [← map_sum Complex.ofRealHom]
      rfl
    · intro n _
      have hu : IsUnit ((n : ℕ) : ZMod 1) :=
        (ZMod.isUnit_iff_coprime n 1).2 (Nat.coprime_one_right n)
      have hchar : (1 : DirichletCharacter ℂ 1) ((n : ℕ) : ZMod 1) = 1 := MulChar.one_apply hu
      simp [hchar]
  have heuler' : ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
        ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) -
      ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      (d.primeFactors.card : ℝ) * Real.log x := by
    simpa only [hsum] using heuler
  have hreal : ‖((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - (x : ℂ)‖ ≤
      Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hschoenfeld
  have hsplit : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
        (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
          ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) - (x : ℂ) =
      ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
            ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) -
        ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) +
      (((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - (x : ℂ)) := by
    ring
  rw [hsplit]
  calc
    ‖_ + _‖ ≤
        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
            ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) -
          ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ +
        ‖((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - (x : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ (d.primeFactors.card : ℝ) * Real.log x +
        Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi) := add_le_add heuler' hreal
    _ = _ := by ring
