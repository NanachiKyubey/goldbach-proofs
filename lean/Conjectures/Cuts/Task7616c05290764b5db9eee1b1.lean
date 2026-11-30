import Mathlib

theorem Conjectures.Cuts.Task7616c05290764b5db9eee1b1 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ x10 < (2 : ℕ), ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  intro x1 hx1 x3 hx3sub hcard2 hcard3 hx7
  refine ⟨1 / 2, (x1 : ℝ) + 1, by norm_num, by norm_num, by positivity, ?_⟩
  intro x10 hx10
  set A : Finset ℕ := {x12 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} with hA
  set B : Finset ℕ := A.filter (fun x12 => Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)) with hB
  have hsub : A ⊆ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) := by
    intro x hx
    rw [hA] at hx
    exact (Finset.mem_filter.mp hx).1
  have hAcard : A.card ≤ x1 := by
    have hsub2 : A ⊆ Finset.range (x1 ^ x10) := by
      intro x hx
      have h := hsub hx
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
    have h1 : A.card ≤ (Finset.range (x1 ^ x10)).card := Finset.card_le_card hsub2
    rw [Finset.card_range] at h1
    have hk : x10 = 0 ∨ x10 = 1 := by omega
    rcases hk with rfl | rfl
    · simp only [pow_zero] at h1
      omega
    · simpa only [pow_one] using h1
  have hBA : B.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hpow : (1 : ℝ) ≤ ((1 : ℝ) + ↑A.card) ^ ((1 : ℝ) - 1 / 2) := by
    apply Real.one_le_rpow
    · have h := Nat.cast_nonneg (α := ℝ) A.card
      linarith
    · norm_num
  calc (↑B.card : ℝ) ≤ ↑A.card := by exact_mod_cast hBA
    _ ≤ (x1 : ℝ) := by exact_mod_cast hAcard
    _ ≤ (x1 : ℝ) + 1 := by linarith
    _ ≤ ((x1 : ℝ) + 1) * ((1 : ℝ) + ↑A.card) ^ ((1 : ℝ) - 1 / 2) := by
        nlinarith [hpow, Nat.cast_nonneg (α := ℝ) A.card]
