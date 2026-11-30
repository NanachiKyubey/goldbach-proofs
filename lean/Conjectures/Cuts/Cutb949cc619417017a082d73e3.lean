import Mathlib

open MeasureTheory

/-!
Bridge for L-goldbach-cut-253ebea30a38e47ea036bc3e.

The frozen statement bounds the eighth moment of a cubic Weyl sum over the full unit interval.
The bridge asks for the same bound on each half of the interval and adds the two pieces, taking
twice the larger constant.
-/

-- child 1 zh: 单位区间左半段 (0,1/2] 上的八阶矩上界，形如 C·M^ε·|A|⁵。
-- child 1 en: The eighth-moment bound on the left half (0, 1/2] of the unit interval.

-- child 2 zh: 单位区间右半段 (1/2,1] 上的同一上界。
-- child 2 en: The same bound on the right half (1/2, 1].

theorem Conjectures.Cuts.Cutb949cc619417017a082d73e3
    (h₁ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10); ∫ (x11 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10); ∫ (x11 : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) :
    (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10); ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) := by
  intro P hdeg e he
  dsimp only
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁ P hdeg e he
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂ P hdeg e he
  refine ⟨2 * max C₁ C₂, by positivity, fun M hM A hA => ?_⟩
  have b1 := hT₁ M hM A hA
  have b2 := hT₂ M hM A hA
  have hX : (0 : ℝ) ≤ (M : ℝ) ^ e * (A.card : ℝ) ^ (5 : ℕ) := by positivity
  have hcont : Continuous fun x : ℝ => ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x)‖ ^ (8 : ℕ) := by fun_prop
  have hi1 : IntervalIntegrable (fun x : ℝ => ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x)‖ ^ (8 : ℕ)) volume (0 : ℝ) (1 / 2 : ℝ) :=
    hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x)‖ ^ (8 : ℕ)) volume (1 / 2 : ℝ) (1 : ℝ) :=
    hcont.intervalIntegrable _ _
  have hsplit : ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x11)‖ ^ (8 : ℕ)
      = (∫ (x11 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x11)‖ ^ (8 : ℕ))
        + (∫ (x11 : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), ‖∑ a ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑a) P) * ↑x11)‖ ^ (8 : ℕ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [hsplit]
  have hmax1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hmax2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
  nlinarith [b1, b2, hX, hmax1, hmax2]
