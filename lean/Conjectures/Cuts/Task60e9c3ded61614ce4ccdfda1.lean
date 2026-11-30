import Mathlib

namespace Conjectures.Cuts.Task60e9c3ded61614ce4ccdfda1_aux

/-- The exceptional set of the cut is contained in the window `Icc (x7 - x8) x7`. -/
lemma exc_subset (x7 x8 : ℕ) :
    {x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
        ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
          Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13} ⊆
      (↑(Finset.Icc (x7 - x8) x7) : Set ℕ) := by
  intro n hn
  exact hn.1

/-- Hence its cardinality is at most the length of the window. -/
lemma exc_ncard_le (x7 x8 : ℕ) :
    {x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
        ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
          Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard ≤ x8 + 1 := by
  have h := Set.ncard_le_ncard (exc_subset x7 x8)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h
  omega

end Conjectures.Cuts.Task60e9c3ded61614ce4ccdfda1_aux

theorem Conjectures.Cuts.Task60e9c3ded61614ce4ccdfda1 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), x3 = (0 : ℕ) → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) ≤ √(↑x7 : ℝ) → (↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧ Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x3 := by
  intro x1 _ x3 hx3
  refine ⟨2, by norm_num, 3, ?_⟩
  intro x7 x8 hx7 _ hpow _
  subst hx3
  simp only [pow_zero, div_one]
  have h1 : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x7)
  have h2 : (0 : ℝ) ≤ (7 / 120 : ℝ) + x1 := by positivity
  have h3 : (1 : ℝ) ≤ (x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) := Real.one_le_rpow h1 h2
  have h4 : (1 : ℝ) ≤ (x8 : ℝ) := le_trans h3 hpow
  have hcard : {x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
      ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
        Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard ≤ x8 + 1 :=
    Conjectures.Cuts.Task60e9c3ded61614ce4ccdfda1_aux.exc_ncard_le x7 x8
  have hcardR : (↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
      ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
        Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℝ) ≤ (x8 : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith
