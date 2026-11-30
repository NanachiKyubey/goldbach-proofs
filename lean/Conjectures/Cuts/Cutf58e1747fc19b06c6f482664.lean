import Mathlib

open scoped BigOperators

-- child 1 zh: 对三次整系数多项式，在冻结窄主弧上控制任意支撑的倍增高度弱八阶矩，支撑指数为五。
-- child 1 en: Prove the frozen narrow-major-arc weak eighth-moment bound for cubic integer polynomials, with fifth-power support size.
-- child 2 zh: 对四次整系数多项式，在冻结窄主弧上控制任意支撑的倍增高度弱八阶矩，支撑指数为四。
-- child 2 en: Prove the frozen narrow-major-arc weak eighth-moment bound for quartic integer polynomials, with fourth-power support size.
-- child 3 zh: 对次数至少为五的整系数多项式，在冻结窄主弧上控制任意支撑的倍增高度弱八阶矩，支撑指数为四。
-- child 3 en: Prove the frozen narrow-major-arc weak eighth-moment bound for integer polynomials of degree at least five, with fourth-power support size.

theorem Conjectures.Cuts.Cutf58e1747fc19b06c6f482664
    (cubic : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ))
    (quartic : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ))
    (high : ∀ (x1 : Polynomial ℤ),   (5 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x6.sqrt ∧ ∃ (x13 : ℤ), |↑x12 * ↑x1.leadingCoeff * x11 - ↑x13| ≤ ↑x6.sqrt / ↑x6 ^ x1.natDegree};                   ∀ (x12 : ℕ), ((2 : ℝ) ^ x12) ^ (8 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real ({x13 : ℝ | (2 : ℝ) ^ x12 ≤ ‖x10 x13‖} ∩ x11) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro P hP ε hε
  by_cases h3 : P.natDegree=3
  · exact cubic P h3 ε hε
  by_cases h4 : P.natDegree=4
  · exact quartic P h4 ε hε
  exact high P (by omega) ε hε
