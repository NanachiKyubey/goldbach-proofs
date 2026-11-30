import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 en: Outside the wide arcs, bound the absolute real part by half the original power bound.
-- child 1 zh: 在扩宽弧之外，将指数和实部的绝对值控制在原幂次上界的一半以内。
-- child 2 en: Outside the wide arcs, bound the absolute imaginary part by half the original power bound.
-- child 2 zh: 在扩宽弧之外，将指数和虚部的绝对值控制在原幂次上界的一半以内。

theorem Conjectures.Cuts.Cutbe067fe0d2d6b94414b1563d
    (hReal : let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
            (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
          let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
          let B := fun n : ℕ => ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊
          let H := fun n : ℕ => 256 * B n * Q n
          let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
            1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧ a.Coprime q ∧
            |t - (a : ℝ) / q| ≤ (H n : ℝ) / ((q : ℝ) * n)}
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            t ∉ arcs n → |(S n t).re| ≤ (n : ℝ) ^ (3/4 + δ) / 2)
    (hImag : let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n + 1),
            (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
          let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
          let B := fun n : ℕ => ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊
          let H := fun n : ℕ => 256 * B n * Q n
          let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
            1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧ a.Coprime q ∧
            |t - (a : ℝ) / q| ≤ (H n : ℝ) / ((q : ℝ) * n)}
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            t ∉ arcs n → |(S n t).im| ≤ (n : ℝ) ^ (3/4 + δ) / 2) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)) := by
  intro E S Q B H arcs δ hδ
  obtain ⟨Tr, hr⟩ := hReal δ hδ
  obtain ⟨Ti, hi⟩ := hImag δ hδ
  refine ⟨max Tr Ti, ?_⟩
  intro n hn t ht hOutside
  have realBound := hr n ((le_max_left Tr Ti).trans hn) t ht hOutside
  have imagBound := hi n ((le_max_right Tr Ti).trans hn) t ht hOutside
  exact (Complex.norm_le_abs_re_add_abs_im (S n t)).trans
    ((add_le_add realBound imagBound).trans_eq (add_halves _))
