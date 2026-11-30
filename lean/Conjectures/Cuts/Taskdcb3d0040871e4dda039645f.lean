import Mathlib

namespace Conjectures.Cuts.Taskdcb3d0040871e4dda039645f_aux

theorem short_band_normalization_scale :
∀ (x1 : ℕ),   (1 : ℕ) ≤ x1 →     have x3 : Finset ℕ := {x3 ∈ Finset.Icc (1 : ℕ) x1 | (2 : ℕ) * x1 ≤ x3 ^ (2 : ℕ) ∧ x3 ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ)};     have x4 : ℝ := ((1 : ℝ) + ↑x3.card) / (↑x1 + (1 : ℝ)) ^ (1 / 32 : ℝ);     (0 : ℝ) < x4 ∧ x4 ≤ (2 : ℝ) * ↑x1 ^ (61 / 96 : ℝ) := by
  intro x1 hx1
  set S : Finset ℕ := {x3 ∈ Finset.Icc (1 : ℕ) x1 | (2 : ℕ) * x1 ≤ x3 ^ (2 : ℕ) ∧ x3 ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ)}
  have hS : ∀ m ∈ S, (1 : ℕ) ≤ m ∧ m ≤ x1 ∧ m ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2.2⟩
  have hx0 : (0 : ℝ) ≤ (x1 : ℝ) := Nat.cast_nonneg x1
  have hx1r : (1 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx1
  have hxpos : (0 : ℝ) < (x1 : ℝ) := by linarith
  have hy0 : (0 : ℝ) ≤ (x1 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  have hy1 : (1 : ℝ) ≤ (x1 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hx1r (by norm_num)
  have hmem : ∀ m ∈ S, (m : ℝ) ≤ (x1 : ℝ) ^ (2 / 3 : ℝ) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := hS m hm
    have h3r : (m : ℝ) ^ (3 : ℕ) ≤ (x1 : ℝ) ^ (2 : ℕ) := by exact_mod_cast h3
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have key : ((m : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ ((x1 : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h3r (by norm_num)
    have l1 : ((m : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
    have l2 : ((x1 : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) = (x1 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    linarith [key, l1, l2]
  have hsub : S ⊆ Finset.Icc (1 : ℕ) ⌊(x1 : ℝ) ^ (2 / 3 : ℝ)⌋₊ := by
    intro m hm
    rw [Finset.mem_Icc]
    exact ⟨(hS m hm).1, Nat.le_floor (hmem m hm)⟩
  have hcard : ((S.card : ℕ) : ℝ) ≤ (x1 : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : S.card ≤ (Finset.Icc (1 : ℕ) ⌊(x1 : ℝ) ^ (2 / 3 : ℝ)⌋₊).card := Finset.card_le_card hsub
    have h2 : (Finset.Icc (1 : ℕ) ⌊(x1 : ℝ) ^ (2 / 3 : ℝ)⌋₊).card = ⌊(x1 : ℝ) ^ (2 / 3 : ℝ)⌋₊ := by
      rw [Nat.card_Icc]; omega
    have h3 : ((S.card : ℕ) : ℝ) ≤ ((⌊(x1 : ℝ) ^ (2 / 3 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1.trans_eq h2
    linarith [Nat.floor_le hy0]
  refine ⟨?_, ?_⟩
  · have hnum : (0 : ℝ) < 1 + ((S.card : ℕ) : ℝ) := by positivity
    have hden : (0 : ℝ) < ((x1 : ℝ) + 1) ^ (1 / 32 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    exact div_pos hnum hden
  · have hnum : (1 : ℝ) + ((S.card : ℕ) : ℝ) ≤ 2 * (x1 : ℝ) ^ (2 / 3 : ℝ) := by linarith
    have hden : (x1 : ℝ) ^ (1 / 32 : ℝ) ≤ ((x1 : ℝ) + 1) ^ (1 / 32 : ℝ) :=
      Real.rpow_le_rpow hx0 (by linarith) (by norm_num)
    have hdenpos : (0 : ℝ) < (x1 : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have step1 : (1 + ((S.card : ℕ) : ℝ)) / ((x1 : ℝ) + 1) ^ (1 / 32 : ℝ) ≤
        2 * (x1 : ℝ) ^ (2 / 3 : ℝ) / ((x1 : ℝ) + 1) ^ (1 / 32 : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have step2 : 2 * (x1 : ℝ) ^ (2 / 3 : ℝ) / ((x1 : ℝ) + 1) ^ (1 / 32 : ℝ) ≤
        2 * (x1 : ℝ) ^ (2 / 3 : ℝ) / (x1 : ℝ) ^ (1 / 32 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hdenpos]
      exact mul_le_mul_of_nonneg_left hden (by positivity)
    have hsub' : (x1 : ℝ) ^ (2 / 3 : ℝ) / (x1 : ℝ) ^ (1 / 32 : ℝ) = (x1 : ℝ) ^ (61 / 96 : ℝ) := by
      rw [← Real.rpow_sub hxpos]
      norm_num
    have step3 : 2 * (x1 : ℝ) ^ (2 / 3 : ℝ) / (x1 : ℝ) ^ (1 / 32 : ℝ) = 2 * (x1 : ℝ) ^ (61 / 96 : ℝ) := by
      rw [mul_div_assoc, hsub']
    linarith

end Conjectures.Cuts.Taskdcb3d0040871e4dda039645f_aux

theorem Conjectures.Cuts.Taskdcb3d0040871e4dda039645f :
∀ (x1 : ℕ),   (1 : ℕ) ≤ x1 →     have x3 : Finset ℕ := {x3 ∈ Finset.Icc (1 : ℕ) x1 | (2 : ℕ) * x1 ≤ x3 ^ (2 : ℕ) ∧ x3 ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ)};     have x4 : ℝ := ((1 : ℝ) + ↑x3.card) / (↑x1 + (1 : ℝ)) ^ (1 / 32 : ℝ);     (0 : ℝ) < x4 ∧ x4 ≤ (2 : ℝ) * ↑x1 ^ (61 / 96 : ℝ) :=
  Conjectures.Cuts.Taskdcb3d0040871e4dda039645f_aux.short_band_normalization_scale
