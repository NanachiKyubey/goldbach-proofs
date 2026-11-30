import Mathlib

-- Halving the two-witness cardinality bound at x5 = 10^6. Both halves keep their own witnesses
-- (x3, x4); the parent takes the maximum of both x3 values and of both thresholds, valid because
-- the right-hand side is monotone in x3 (the denominator is positive for x5 >= 2).
-- Source: frozen statement of L-goldbach-cut-1280d629fec177c92b2fa8f5.
-- child 1 zh: 2 <= x5 <= 10^6 段上的双见证基数上界。
-- child 1 en: Two-witness cardinality bound on the segment 2 <= x5 <= 10^6.
-- child 2 zh: x5 >= 10^6 段上的双见证基数上界。
-- child 2 en: Two-witness cardinality bound on the tail x5 >= 10^6.

theorem Conjectures.Cuts.Cutc1cf83b9fb5f27de98c5a008
    (h₁ : (∀ (x1 x2 : ℕ), ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (6 : ℕ) → ∀ (x8 : Finset ℕ), (∀ (x9 : ℕ), x9 ∈ x8 ↔ x9 ∈ Finset.Icc x5 ((2 : ℕ) * x5) ∧ ∃ x10 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, ∃ x11 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, x10.Coprime x11 ∧ x9.Coprime (x10 * x11) ∧ x9 % (2 : ℕ) = (x10 + x11) % (2 : ℕ) ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x10 * x12 + x11 * x13 = x9 ∧ |↑(x10 * x12) - ↑x9 / (2 : ℝ)| ≤ √↑x9 ∧ |↑(x11 * x13) - ↑x9 / (2 : ℝ)| ≤ √↑x9) → ↑x8.card ≤ x3 * ↑x5 / Real.log ((2 : ℝ) * ↑x5) ^ x2))
    (h₂ : (∀ (x1 x2 : ℕ), ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), (10 : ℕ) ^ (6 : ℕ) ≤ x5 → x4 ≤ x5 → (2 : ℕ) ≤ x5 → ∀ (x8 : Finset ℕ), (∀ (x9 : ℕ), x9 ∈ x8 ↔ x9 ∈ Finset.Icc x5 ((2 : ℕ) * x5) ∧ ∃ x10 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, ∃ x11 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, x10.Coprime x11 ∧ x9.Coprime (x10 * x11) ∧ x9 % (2 : ℕ) = (x10 + x11) % (2 : ℕ) ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x10 * x12 + x11 * x13 = x9 ∧ |↑(x10 * x12) - ↑x9 / (2 : ℝ)| ≤ √↑x9 ∧ |↑(x11 * x13) - ↑x9 / (2 : ℝ)| ≤ √↑x9) → ↑x8.card ≤ x3 * ↑x5 / Real.log ((2 : ℝ) * ↑x5) ^ x2)) :
    (∀ (x1 x2 : ℕ), ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → ∀ (x8 : Finset ℕ), (∀ (x9 : ℕ), x9 ∈ x8 ↔ x9 ∈ Finset.Icc x5 ((2 : ℕ) * x5) ∧ ∃ x10 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, ∃ x11 ∈ Finset.Icc (1 : ℕ) ⌊Real.log ↑x5 ^ x1⌋₊, x10.Coprime x11 ∧ x9.Coprime (x10 * x11) ∧ x9 % (2 : ℕ) = (x10 + x11) % (2 : ℕ) ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x10 * x12 + x11 * x13 = x9 ∧ |↑(x10 * x12) - ↑x9 / (2 : ℝ)| ≤ √↑x9 ∧ |↑(x11 * x13) - ↑x9 / (2 : ℝ)| ≤ √↑x9) → ↑x8.card ≤ x3 * ↑x5 / Real.log ((2 : ℝ) * ↑x5) ^ x2) := by
  intro x1 x2
  obtain ⟨a1, ha1p, a4, ha4⟩ := h₁ x1 x2
  obtain ⟨b1, hb1p, b4, hb4⟩ := h₂ x1 x2
  refine ⟨max a1 b1, lt_of_lt_of_le ha1p (le_max_left a1 b1), max a4 b4, ?_⟩
  intro x5 hx5 hx5b
  have h2x : (1 : ℝ) < (2 : ℝ) * (x5 : ℝ) := by exact_mod_cast (show 1 < 2 * x5 by omega)
  have hL : (0 : ℝ) ≤ (Real.log ((2 : ℝ) * (x5 : ℝ)) ^ x2) := le_of_lt (pow_pos (Real.log_pos h2x) x2)
  have hA : a1 ≤ max a1 b1 := le_max_left _ _
  have hB : b1 ≤ max a1 b1 := le_max_right _ _
  by_cases h : x5 ≤ (10 : ℕ) ^ (6 : ℕ)
  · intro x8 hchar
    have hstep : a1 * (x5 : ℝ) / (Real.log ((2 : ℝ) * (x5 : ℝ)) ^ x2) ≤ max a1 b1 * (x5 : ℝ) / (Real.log ((2 : ℝ) * (x5 : ℝ)) ^ x2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg x5)) hL
    exact le_trans (ha4 x5 (le_trans (le_max_left a4 b4) hx5) hx5b h x8 hchar) hstep
  · intro x8 hchar
    have hstep : b1 * (x5 : ℝ) / (Real.log ((2 : ℝ) * (x5 : ℝ)) ^ x2) ≤ max a1 b1 * (x5 : ℝ) / (Real.log ((2 : ℝ) * (x5 : ℝ)) ^ x2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg x5)) hL
    exact le_trans (hb4 x5 (le_of_lt (not_le.mp h)) (le_trans (le_max_right a4 b4) hx5) hx5b x8 hchar) hstep
