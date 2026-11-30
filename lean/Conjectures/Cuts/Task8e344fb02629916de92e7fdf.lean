import Mathlib

theorem Conjectures.Cuts.Task8e344fb02629916de92e7fdf :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), Nat.Prime x2 → x2 ≤ (3 : ℕ) → ∃ (x5 : Finset (ℕ × ℕ)), ((∀ x6 ∈ x5, x6.1 < x2 ∧ x6.2 < x2) ∧ ∀ x6 ∈ x5, ∀ x8 ∈ x5, ∀ x10 ∈ x5, x6 ≠ x8 → x6 ≠ x10 → x8 ≠ x10 → ((↑x8.1 : ℤ) - (↑x6.1 : ℤ)) * ((↑x10.2 : ℤ) - (↑x6.2 : ℤ)) ≠ ((↑x8.2 : ℤ) - (↑x6.2 : ℤ)) * ((↑x10.1 : ℤ) - (↑x6.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑x2 : ℝ) ≤ (↑x5.card : ℝ)) := by
  refine ⟨1 / 2, by norm_num, fun p hp hle => ?_⟩
  have hge2 : 2 ≤ p := hp.two_le
  interval_cases p
  · let S2 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 1)}
    refine ⟨S2, by decide, ?_⟩
    have hc : S2.card = 4 := by decide
    rw [hc]
    norm_num
  · let S3 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)}
    refine ⟨S3, by decide, ?_⟩
    have hc : S3.card = 6 := by decide
    rw [hc]
    norm_num
