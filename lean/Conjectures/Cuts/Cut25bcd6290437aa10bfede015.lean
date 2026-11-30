import Mathlib

-- child 1 zh: 有限头部：在 x5 落在不超过 2 的小范围时，模 6 余 4 的计数满足指数为 1 减 x3 的幂次上界。
-- child 1 en: Finite head: on the small range x5 at most 2, the count of targets congruent to 4 modulo 6 obeys the power bound with exponent 1 minus x3.
-- child 2 zh: 尾部：在 x5 至少为 3 时，模 6 余 4 的计数满足指数为 1 减 x3 的幂次上界。
-- child 2 en: Tail: for x5 at least 3, the count of targets congruent to 4 modulo 6 obeys the power bound with exponent 1 minus x3.

theorem Conjectures.Cuts.Cut25bcd6290437aa10bfede015
    (hHead : let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ (2 : ℕ) → (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))
    (hTail : let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (3 : ℕ) ≤ x5 → (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) :
    let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3) := by
  classical
  dsimp only at hHead hTail ⊢
  obtain ⟨a, ha0, ha1, Ta, ha⟩ := hHead
  obtain ⟨b, hb0, hb1, Tb, hb⟩ := hTail
  refine ⟨min a b, lt_min ha0 hb0, (min_lt_iff).2 (Or.inl ha1), max (max Ta Tb) 2, ?_⟩
  intro X hX
  have hTa : Ta ≤ X := (le_max_left Ta Tb).trans ((le_max_left (max Ta Tb) 2).trans hX)
  have hTb : Tb ≤ X := (le_max_right Ta Tb).trans ((le_max_left (max Ta Tb) 2).trans hX)
  have hX2 : 2 ≤ X := (le_max_right (max Ta Tb) 2).trans hX
  have hXR : (1 : ℝ) < (X : ℝ) := by exact_mod_cast hX2
  by_cases hhead : X ≤ 2
  · refine (ha X hTa hhead).trans ?_
    apply (Real.rpow_le_rpow_left_iff hXR).2
    linarith [min_le_left a b]
  · have htail : 3 ≤ X := by omega
    refine (hb X hTb htail).trans ?_
    apply (Real.rpow_le_rpow_left_iff hXR).2
    linarith [min_le_right a b]
