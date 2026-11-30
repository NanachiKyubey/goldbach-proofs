import Mathlib

namespace Conjectures.Cuts.Taskaa26373ff4b0470aecc48322_aux

/-- The base set of digit strings of length `k` over `x3`. -/
private def base (x1 : ℕ) (x3 : Finset ℕ) (k : ℕ) : Finset ℕ :=
  {x12 ∈ Finset.range (x1 ^ k) | (∀ x13 < k, x12 / x1 ^ x13 % x1 ∈ x3) ∧
    ∀ x13 < k, x13 + (1 : ℕ) < k →
      x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}

/-- The exception subset of the base set. -/
private def exc (x1 : ℕ) (x3 : Finset ℕ) (k : ℕ) : Finset ℕ :=
  {x12 ∈ base x1 x3 k | Even x12 ∧
    ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}

private theorem exc_subset (x1 : ℕ) (x3 : Finset ℕ) (k : ℕ) :
    exc x1 x3 k ⊆ base x1 x3 k := Finset.filter_subset _ _

private theorem base_zero (x1 : ℕ) (x3 : Finset ℕ) :
    base x1 x3 0 ⊆ Finset.range 1 := by
  intro y hy
  have hy' : y ∈ Finset.range (x1 ^ (0 : ℕ)) ∧ _ := Finset.mem_filter.mp hy
  simpa using hy'.1

private theorem base_one (x1 : ℕ) (x3 : Finset ℕ) :
    base x1 x3 1 ⊆ x3 := by
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  have hlt : y < x1 := by simpa using hy'.1
  have h0 : y / x1 ^ (0 : ℕ) % x1 ∈ x3 := hy'.2.1 0 (by decide)
  have h1 : y / x1 ^ (0 : ℕ) % x1 = y := by
    simp [Nat.mod_eq_of_lt hlt]
  rw [h1] at h0
  exact h0

end Conjectures.Cuts.Taskaa26373ff4b0470aecc48322_aux

theorem Conjectures.Cuts.Taskaa26373ff4b0470aecc48322 :
∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ x10 < (2 : ℕ), ↑{x12 ∈ {x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8) := by
  intro x1 hx1 x3 hsub hcard2 hcard3 hex
  refine ⟨(1 : ℝ) / 2, (x3.card : ℝ), by norm_num, by norm_num, ?_, ?_⟩
  · exact Nat.cast_pos.mpr (by omega)
  · intro x10 hx10
    have hk : x10 = 0 ∨ x10 = 1 := by omega
    set A : Finset ℕ :=
      {x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧
        ∀ x13 < x10, x13 + (1 : ℕ) < x10 →
          x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} with hA
    set E : Finset ℕ :=
      {x12 ∈ A | Even x12 ∧
        ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)} with hE
    have hEA : E ⊆ A := Finset.filter_subset _ _
    have hAcard : A.card ≤ x3.card := by
      rcases hk with rfl | rfl
      · have h1 : A ⊆ Finset.range 1 := by
          rw [hA]
          exact Conjectures.Cuts.Taskaa26373ff4b0470aecc48322_aux.base_zero x1 x3
        have h2 : A.card ≤ 1 := by
          calc A.card ≤ (Finset.range 1).card := Finset.card_le_card h1
            _ = 1 := Finset.card_range 1
        omega
      · have h1 : A ⊆ x3 := by
          rw [hA]
          exact Conjectures.Cuts.Taskaa26373ff4b0470aecc48322_aux.base_one x1 x3
        exact Finset.card_le_card h1
    have hrpow : (1 : ℝ) ≤ ((1 : ℝ) + (A.card : ℝ)) ^ ((1 : ℝ) - (1 : ℝ) / 2) := by
      refine Real.one_le_rpow ?_ (by norm_num)
      have : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      linarith
    calc ((E.card : ℕ) : ℝ)
        ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hEA
      _ = (A.card : ℝ) * 1 := by ring
      _ ≤ (x3.card : ℝ) * ((1 : ℝ) + (A.card : ℝ)) ^ ((1 : ℝ) - (1 : ℝ) / 2) :=
          mul_le_mul (by exact_mod_cast hAcard) hrpow (by norm_num) (Nat.cast_nonneg _)
