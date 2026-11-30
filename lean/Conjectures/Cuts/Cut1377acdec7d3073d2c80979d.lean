import Mathlib

theorem Conjectures.Cuts.Cut1377acdec7d3073d2c80979d
    (h₁ :
    ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → x2 ≤ (1000000 : ℕ) →
      ↑{x4 ∈ Finset.Icc (x2 / (2 : ℕ) + (1 : ℕ)) x2 |
        Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)),
          ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧
            ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧
            ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card
      ≤ (1000000 : ℝ) * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ)))
    (h₂ :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧
      ∀ (x2 : ℕ), (1000000 : ℕ) < x2 →
        ↑{x4 ∈ Finset.Icc (x2 / (2 : ℕ) + (1 : ℕ)) x2 |
          Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)),
            ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧
              ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧
              ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card
        ≤ x1 * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ↑{x4 ∈ Finset.Icc (x2 / (2 : ℕ) + (1 : ℕ)) x2 | Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)), ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧ ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧ ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x1 * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ))) := by
  obtain ⟨c, hc, hlarge⟩ := h₂
  refine ⟨max (1000000 : ℝ) c, lt_of_lt_of_le hc (le_max_right _ _), ?_⟩
  intro x2 hx2
  have hpow : 0 ≤ (x2 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h : x2 ≤ 1000000
  · exact (h₁ x2 hx2 h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · exact (hlarge x2 (lt_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
