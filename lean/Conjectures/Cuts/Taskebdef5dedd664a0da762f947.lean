import Mathlib

/-- The union of the closed arcs around reduced fractions of denominator at most `B` is measurable. -/
theorem arcBand_measurable :
    ∀ (B : ℕ) (r : ℕ → ℝ), MeasurableSet {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ r q} := by
  intro B r
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  simp only [← and_assoc]
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  have hcont : Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) :=
    (continuous_id.sub continuous_const).abs
  exact (isClosed_le hcont continuous_const).measurableSet

theorem Conjectures.Cuts.Taskebdef5dedd664a0da762f947 : (∀ (x1 x2 x3 : ℕ), MeasurableSet {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑x3 / (↑x5 * ↑x1)}) := by
  intro n C H
  exact arcBand_measurable C (fun q => (H : ℝ) / ((q : ℝ) * (n : ℝ)))
