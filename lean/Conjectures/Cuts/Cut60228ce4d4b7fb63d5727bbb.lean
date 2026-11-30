import Mathlib

-- child 1 zh: 对任意四次整系数多项式，满足显式远端短区间条件的所有支撑，其八阶矩至多为 256 乘支撑基数的四次方。
-- child 1 en: For any degree-four integer polynomial, every support in an explicit distant short interval has eighth moment at most 256 times the fourth power of its cardinality.
-- child 2 zh: 对不包含于上述任何远端短区间的支撑，证明原定量八阶矩界，常数只依赖多项式和正参数。
-- child 2 en: Establish the original quantitative eighth-moment bound for supports contained in none of those distant short intervals, with constants depending only on the polynomial and positive parameter.

theorem Conjectures.Cuts.Cut60228ce4d4b7fb63d5727bbb
    (hshort : ∀ P : Polynomial ℤ, P.natDegree = 4 → ∀ X H : ℕ,
  (32 * ((P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs + (P.coeff 4).natAbs + 1)) * (H+1)^4 ≤ X → ∀ A : Finset ℕ, A ⊆ Finset.Icc X (X+H) →
  let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
  intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤ 256*(A.card:ℝ)^4)
    (hremainder : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (¬(∃ X H : ℕ, (32 * ((x1.coeff 1).natAbs + (x1.coeff 2).natAbs + (x1.coeff 3).natAbs + (x1.coeff 4).natAbs + 1)) * (H+1)^4 ≤ X ∧ x8 ⊆ Finset.Icc X (X+H))) →                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ)) := by
  intro P hP ε hε
  obtain ⟨C,hC,hbound⟩ := hremainder P hP ε hε
  refine ⟨C+256, by linarith, ?_⟩
  intro M hM A hA
  have hp : (1:ℝ) ≤ (M:ℝ)^ε :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  by_cases hf : ∃ X H : ℕ, (32 * ((P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs + (P.coeff 4).natAbs + 1)) * (H+1)^4 ≤ X ∧ A ⊆ Finset.Icc X (X+H)
  · obtain ⟨X,H,hX,hwindow⟩ := hf
    have hs := hshort P hP X H hX A hwindow
    have hc : (256:ℝ) ≤ (C+256)*(M:ℝ)^ε := by
      calc
        256 ≤ C+256 := by linarith
        _ ≤ (C+256)*(M:ℝ)^ε := le_mul_of_one_le_right (by positivity) hp
    exact hs.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · have hs := hbound M hM A hA hf
    exact hs.trans (by gcongr; linarith)
