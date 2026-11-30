import Mathlib

namespace Conjectures.Cuts.Taskb8f0aa69aa304cfbca8a470b_aux

private lemma card_bound (x5 x6 : ℕ) :
    ({x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) |
        Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)),
          Nat.Prime x11 ∧ Nat.Prime (x10 - x11)} : Finset ℕ).card ≤ x6 + 1 := by
  have hsub : ({x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) |
        Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)),
          Nat.Prime x11 ∧ Nat.Prime (x10 - x11)} : Finset ℕ) ⊆
      Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) := Finset.filter_subset _ _
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  omega

end Conjectures.Cuts.Taskb8f0aa69aa304cfbca8a470b_aux

theorem Conjectures.Cuts.Taskb8f0aa69aa304cfbca8a470b :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑{x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ) := by
  intro x1 hx1
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x5 x6 hx5 _ hxpow
  have hexp : (0 : ℝ) < (1 / 18 : ℝ) + x1 := by linarith
  have hx5pos : (0 : ℝ) < (x5 : ℝ) := by
    have : (1 : ℕ) ≤ x5 := hx5
    exact_mod_cast (Nat.succ_le_iff.mp hx5)
  have hpos : (0 : ℝ) < (x5 : ℝ) ^ ((1 / 18 : ℝ) + x1) :=
    Real.rpow_pos_of_pos hx5pos _
  have hx6pos : (0 : ℝ) < (x6 : ℝ) := lt_of_lt_of_le hpos hxpow
  have hx6 : 1 ≤ x6 := by
    have : (0 : ℕ) < x6 := by exact_mod_cast hx6pos
    omega
  have hcard := Conjectures.Cuts.Taskb8f0aa69aa304cfbca8a470b_aux.card_bound x5 x6
  have hcardR : (({x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) |
        Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)),
          Nat.Prime x11 ∧ Nat.Prime (x10 - x11)} : Finset ℕ).card : ℝ) ≤ (x6 : ℝ) + 1 := by
    exact_mod_cast hcard
  rw [pow_zero, div_one]
  have hx6R : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6
  linarith
