import Mathlib

theorem Conjectures.Cuts.Task1292888375c787e40cf2e6a2 : (∃ (x1 : Set ℕ), (∀ x2 ∈ x1, Nat.Prime x2) ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → ↑(x1 ∩ ↑(Finset.Icc (1 : ℕ) x3)).ncard ≤ x2 * √↑x3) := by
  refine ⟨(∅ : Set ℕ), ?_, ⟨1, by norm_num, ?_⟩⟩
  · simp
  · intro X hX
    have h0 : (∅ ∩ (↑(Finset.Icc (1 : ℕ) X) : Set ℕ)).ncard = 0 := by simp
    rw [h0]
    have hs : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hc : ((0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hc]
    nlinarith

