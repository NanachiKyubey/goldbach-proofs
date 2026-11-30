import Mathlib

theorem Conjectures.Cuts.Taske292e9010719c6fb13e03b22 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (20 : ℕ) → Even x2 → (27 / 25 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6).minFac ∧ Nat.Prime ((x2 - x6) / (x2 - x6).minFac) ∧ x2 < (x2 - x6).minFac ^ (6 : ℕ)}.card := by
  refine ⟨21, ?_⟩
  intro n hn hsmall
  omega
