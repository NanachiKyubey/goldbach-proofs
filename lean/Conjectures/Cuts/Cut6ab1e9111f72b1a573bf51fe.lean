import Mathlib

-- child 1 zh: 下段 x1 不超过一千。
-- child 1 en: Lower segment up to one thousand.
-- child 2 zh: 上段 x1 超过一千。
-- child 2 en: Upper segment above one thousand.

theorem Conjectures.Cuts.Cut6ab1e9111f72b1a573bf51fe
    (hA : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → x1 ≤ (1000 : ℕ) → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ)))
    (hB : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → (1000 : ℕ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ))) :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ (0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23)}.card ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ))) := by
  intro x1 x2 hx x4
  by_cases h : x1 ≤ (1000 : ℕ)
  · exact hA x1 x2 hx h x4
  · exact hB x1 x2 hx (not_le.mp h) x4
