import Mathlib

theorem Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑x6 : ℝ) < (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x11 ∈ Finset.Icc (x5 - x6) x5 | Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ)) := by
  intro x1 hx1
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x5 x6 hx4 hx6 hle hlt
  simp only [pow_zero, div_one]
  have h1x5 : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx4
  have hexp : (0 : ℝ) < (1 / 18 : ℝ) + x1 := by linarith
  have h1x6 : (1 : ℝ) ≤ (x6 : ℝ) := le_trans (Real.one_le_rpow h1x5 hexp.le) hle
  set S : Finset ℕ := {x11 ∈ Finset.Icc (x5 - x6) x5 | Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card} with hS
  have hIcc : (Finset.Icc (x5 - x6) x5).card = x6 + 1 := by
    rw [Nat.card_Icc]
    omega
  have hsub : S ⊆ Finset.Icc (x5 - x6) x5 := by
    rw [hS]
    exact Finset.filter_subset _ _
  have hcard : (S.card : ℝ) ≤ (x6 : ℝ) + 1 := by
    have h0 : S.card ≤ (Finset.Icc (x5 - x6) x5).card := Finset.card_le_card hsub
    have h1 : ((Finset.Icc (x5 - x6) x5).card : ℝ) = (x6 : ℝ) + 1 := by
      rw [hIcc]
      push_cast
      ring
    calc (S.card : ℝ) ≤ ((Finset.Icc (x5 - x6) x5).card : ℝ) := by exact_mod_cast h0
      _ = (x6 : ℝ) + 1 := h1
  linarith
