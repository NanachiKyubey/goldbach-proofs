import Mathlib

-- Cut for L-goldbach-cut-1349a7c0868e848a26b38a9b (module Conjectures.Cuts.Cut9a0e0c1a2ddfd52361fc6394).
-- Splitting the frozen dyadic-reflection statement at x6 = 10^6: both halves carry the
-- same pair of exponents (x3, x4), and the parent merges the two thresholds with max.
-- child 1 zh: 子命题 1（前半段 n ≤ 10^6）：对每一对可容许指数 0 < x3 < 1、x4 > 0，中央反射窗口内的模 6 余 4 陈素数配对缺失目标个数最终不超过 x4·x6^(1−x3)；阈值只在前半段生效。
-- child 1 en: Child 1 (lower half x6 ≤ 10^6): for every admissible pair 0 < x3 < 1 and x4 > 0 the count of missed mod 6 ≡ 4 Chen prime pair targets in the central reflection window is eventually at most x4 * x6^(1-x3); the bound only has to hold on the lower half.
-- child 2 zh: 子命题 2（后半段 10^6 < x6）：同一对可容许指数下，同一幂节省在阈值之后的上半段成立。
-- child 2 en: Child 2 (upper half 10^6 < x6): under the same admissible exponents the identical power saving holds beyond the threshold.

theorem Conjectures.Cuts.Cut9a0e0c1a2ddfd52361fc6394
    (h₁ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); (∀ (x2 x3 : ℕ), Nat.Prime x2 → ∃ x5 ∈ Finset.range x2, ¬x2 ∣ ((6 : ℕ) * x5 + (5 : ℕ)) * ((6 : ℕ) * x5 + (7 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (5 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (7 : ℕ))) →   ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 < (1 : ℝ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 ≤ (10 : ℕ) ^ (6 : ℕ) →                    have x8 : ℕ := x6.sqrt / (12 : ℕ);                   let x9 : ℕ → Prop := fun (x9 : ℕ) => x9 % (6 : ℕ) = (4 : ℕ) ∧ {x10 ∈ Finset.Icc (((x9 - (10 : ℕ)) / (6 : ℕ) + (1 : ℕ)) / (2 : ℕ) - x8) ((x9 - (10 : ℕ)) / (6 : ℕ) / (2 : ℕ) + x8) | x10 ≤ (x9 - (10 : ℕ)) / (6 : ℕ) ∧ x1 ((6 : ℕ) * x10 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * ((x9 - (10 : ℕ)) / (6 : ℕ) - x10) + (5 : ℕ))}.card = (0 : ℕ);                   ↑(Finset.filter x9 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); (∀ (x2 x3 : ℕ), Nat.Prime x2 → ∃ x5 ∈ Finset.range x2, ¬x2 ∣ ((6 : ℕ) * x5 + (5 : ℕ)) * ((6 : ℕ) * x5 + (7 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (5 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (7 : ℕ))) →   ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 < (1 : ℝ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (10 : ℕ) ^ (6 : ℕ) < x6 →                    have x8 : ℕ := x6.sqrt / (12 : ℕ);                   let x9 : ℕ → Prop := fun (x9 : ℕ) => x9 % (6 : ℕ) = (4 : ℕ) ∧ {x10 ∈ Finset.Icc (((x9 - (10 : ℕ)) / (6 : ℕ) + (1 : ℕ)) / (2 : ℕ) - x8) ((x9 - (10 : ℕ)) / (6 : ℕ) / (2 : ℕ) + x8) | x10 ≤ (x9 - (10 : ℕ)) / (6 : ℕ) ∧ x1 ((6 : ℕ) * x10 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * ((x9 - (10 : ℕ)) / (6 : ℕ) - x10) + (5 : ℕ))}.card = (0 : ℕ);                   ↑(Finset.filter x9 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3)) :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); (∀ (x2 x3 : ℕ), Nat.Prime x2 → ∃ x5 ∈ Finset.range x2, ¬x2 ∣ ((6 : ℕ) * x5 + (5 : ℕ)) * ((6 : ℕ) * x5 + (7 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (5 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (7 : ℕ))) →   ∃ (x3 : ℝ),     (0 : ℝ) < x3 ∧       x3 < (1 : ℝ) ∧         ∃ (x4 : ℝ),           (0 : ℝ) < x4 ∧             ∃ (x5 : ℕ),               ∀ (x6 : ℕ),                 x5 ≤ x6 →                   have x8 : ℕ := x6.sqrt / (12 : ℕ);                   let x9 : ℕ → Prop := fun (x9 : ℕ) => x9 % (6 : ℕ) = (4 : ℕ) ∧ {x10 ∈ Finset.Icc (((x9 - (10 : ℕ)) / (6 : ℕ) + (1 : ℕ)) / (2 : ℕ) - x8) ((x9 - (10 : ℕ)) / (6 : ℕ) / (2 : ℕ) + x8) | x10 ≤ (x9 - (10 : ℕ)) / (6 : ℕ) ∧ x1 ((6 : ℕ) * x10 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * ((x9 - (10 : ℕ)) / (6 : ℕ) - x10) + (5 : ℕ))}.card = (0 : ℕ);                   ↑(Finset.filter x9 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3) := by
  dsimp only at h₁ h₂ ⊢
  intro h
  obtain ⟨x5a, h5a⟩ := h₁ h (1 / 2) (by norm_num) (by norm_num) 1 (by norm_num)
  obtain ⟨x5b, h5b⟩ := h₂ h (1 / 2) (by norm_num) (by norm_num) 1 (by norm_num)
  refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, (1 : ℝ), by norm_num, max x5a x5b, ?_⟩
  intro x6 hx
  by_cases hle : x6 ≤ (10 : ℕ) ^ (6 : ℕ)
  · exact h5a x6 (le_trans (le_max_left _ _) hx) hle
  · exact h5b x6 (le_trans (le_max_right _ _) hx) (lt_of_not_ge hle)
