import Mathlib

namespace Conjectures.Cuts.Taskc6d2d7f318e25fa785dc388f_aux

theorem card_bound (x4 : ℕ) (h : 4 ≤ x4) :
    2 * {x6 ∈ Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ)) | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card ≤ x4 := by
  have h1 : {x6 ∈ Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ)) | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card ≤
      (Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ))).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ))).card = (3 : ℕ) * x4 / (4 : ℕ) - x4 / (2 : ℕ) := by
    rw [Nat.card_Ioc]
  omega

end Conjectures.Cuts.Taskc6d2d7f318e25fa785dc388f_aux

theorem Conjectures.Cuts.Taskc6d2d7f318e25fa785dc388f :
∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ)) | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x4 ^ x1 ≤ (1 / 2 : ℝ) * ↑x4 := by
  intro x1 hx1
  subst hx1
  refine ⟨4, fun x4 h4 => ?_⟩
  have hb := Conjectures.Cuts.Taskc6d2d7f318e25fa785dc388f_aux.card_bound x4 h4
  have hcast : (2 : ℝ) * ↑{x6 ∈ Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ)) | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card ≤ (x4 : ℝ) := by exact_mod_cast hb
  have hlog : Real.log (x4 : ℝ) ^ (0 : ℕ) = 1 := pow_zero _
  rw [hlog, mul_one]
  linarith
