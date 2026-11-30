import Mathlib

theorem Conjectures.Cuts.Task74a66622e38aa3c3cf44b84d : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑{x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11) ∧ x11.dist (x10 - x11) ^ (4 : ℕ) ≤ x10 ^ (3 : ℕ)}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ)) := by
  intro x1 hx1
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x5 x6 hx4 hx6 hle
  simp only [pow_zero, div_one]
  have h1x5 : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx4
  have hexp : (0 : ℝ) < (7 / 120 : ℝ) + x1 := by linarith
  have h1x6 : (1 : ℝ) ≤ (x6 : ℝ) := le_trans (Real.one_le_rpow h1x5 hexp.le) hle
  set S : Finset ℕ := {x11 ∈ Finset.Icc (x5 - x6) (x5 - x6 / 2) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x12.dist (x11 - x12) ^ (4 : ℕ) ≤ x11 ^ (3 : ℕ)} with hS
  have hIcc : (Finset.Icc (x5 - x6) (x5 - x6 / 2)).card = (x5 - x6 / 2) + 1 - (x5 - x6) := Nat.card_Icc _ _
  have hsub : S ⊆ Finset.Icc (x5 - x6) (x5 - x6 / 2) := by
    rw [hS]
    exact Finset.filter_subset _ _
  have hcard_nat : S.card ≤ x6 + 1 := by
    have h0 : S.card ≤ (Finset.Icc (x5 - x6) (x5 - x6 / 2)).card := Finset.card_le_card hsub
    rw [hIcc] at h0
    omega
  have hcard : (S.card : ℝ) ≤ (x6 : ℝ) + 1 := by exact_mod_cast hcard_nat
  linarith
