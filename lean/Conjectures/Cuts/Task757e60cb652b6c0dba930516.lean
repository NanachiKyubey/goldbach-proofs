import Mathlib

open Finset MeasureTheory

/-- Integration on a measurable mask preserves the partition of nonzero signed
frequencies into odd frequencies and nonzero even frequencies. -/
theorem Conjectures.Cuts.Task757e60cb652b6c0dba930516 (s : Finset (ℕ × ℕ)) (d : (ℕ × ℕ) → ℤ)
    (f : (ℕ × ℕ) → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (M : Set ℝ) (hM : MeasurableSet M) :
    let J := fun (u : Finset (ℕ × ℕ)) => ∫ t in (0:ℝ)..1, M.indicator (fun v => ∑ i ∈ u, f i v) t
    J (s.filter (fun i => d i ≠ 0)) = J (s.filter (fun i => Odd (d i))) +
      J (s.filter (fun i => d i ≠ 0 ∧ Even (d i))) := by
  intro J
  let O := s.filter (fun i => Odd (d i))
  let V := s.filter (fun i => d i ≠ 0 ∧ Even (d i))
  let F := fun (u : Finset (ℕ × ℕ)) (v : ℝ) => ∑ i ∈ u, f i v
  have split (v : ℝ) : F (s.filter (fun i => d i ≠ 0)) v = F O v + F V v := by
    simp only [F, O, V, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : d i = 0
    · simp [hz]
    · by_cases he : Even (d i)
      · simp [hz, he, Int.not_odd_iff_even.mpr he]
      · simp [hz, he, Int.not_even_iff_odd.mp he]
  have integ (u : Finset (ℕ × ℕ)) : IntervalIntegrable (M.indicator (F u)) volume 0 1 := by
    have hc : Continuous (F u) := continuous_finsetSum _ fun i _ => hf i
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hM, (hc.intervalIntegrable 0 1).2.indicator hM⟩
  change (∫ t in (0:ℝ)..1, M.indicator (F _) t) =
    (∫ t in (0:ℝ)..1, M.indicator (F O) t) + (∫ t in (0:ℝ)..1, M.indicator (F V) t)
  rw [← intervalIntegral.integral_add (integ O) (integ V)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ M
  · simpa only [Set.indicator_of_mem ht] using split t
  · simp [Set.indicator_of_notMem ht]
