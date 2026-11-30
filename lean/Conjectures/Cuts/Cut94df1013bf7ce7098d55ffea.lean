import Mathlib

/-!
## Cut of L-goldbach-selberg-theta-single-log

Frozen target: under the Riemann hypothesis the second moment of the first
difference of the Chebyshev theta function over `[1, x]` is at most
`(25571/10000) * delta * log((20001/10000)/delta) * x^2`.

The range is split at `x / 2`. Each piece is bounded by an independent closed
premise that stays inside the language of the recorded statement (theta is
written out in full, no auxiliary definitions), carries its own integrability
witness, and takes half of the frozen constant budget. Additivity of the
interval integral recombines the halves.
-/

-- child 1 zh: 在黎曼假设下，被积函数在 [1, x/2] 上可积，且该段的二阶矩不超过冻结预算的一半。
-- child 1 en: Under the Riemann hypothesis the integrand is interval-integrable on [1, x/2] and that piece's second moment is at most half the frozen budget.
-- child 2 zh: 在黎曼假设下，被积函数在 [x/2, x] 上可积，且该段的二阶矩不超过冻结预算的一半。
-- child 2 en: Under the Riemann hypothesis the integrand is interval-integrable on [x/2, x] and that piece's second moment is at most half the frozen budget.

theorem Conjectures.Cuts.Cut94df1013bf7ce7098d55ffea
    (h₁ : RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 →
      IntervalIntegrable (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2)
        MeasureTheory.volume (1 : ℝ) (x/2) ∧
      (intervalIntegral (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2) (1 : ℝ) (x/2) MeasureTheory.volume)
        ≤ (1/2)*((25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ))*x^2)
    (h₂ : RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 →
      IntervalIntegrable (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2)
        MeasureTheory.volume (x/2) x ∧
      (intervalIntegral (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2) (x/2) x MeasureTheory.volume)
        ≤ (1/2)*((25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ))*x^2) :
    (let θ := fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ); RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 → (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume) ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2) := by
  intro θ hRH x δ hx hδ0 hδ1
  obtain ⟨hi1, hlo⟩ := h₁ hRH x δ hx hδ0 hδ1
  obtain ⟨hi2, hhi⟩ := h₂ hRH x δ hx hδ0 hδ1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  show (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume)
      ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2
  rw [← hsplit]
  nlinarith [hlo, hhi]
