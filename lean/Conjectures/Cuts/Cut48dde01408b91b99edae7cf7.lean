import Mathlib

-- Romanov unique-representation cut of L-goldbach-cut-0f17fbe8fbeed7d7c45b05c1.
-- Combines an exact Finset/Bonferroni equivalence (provable directly from Mathlib) with
-- a structural split at the Guth-Maynard / Baker-Harman-Pintz boundary H = X^(3/5).

-- child 1 zh: 组合反演等价恒等式：对任意整数区间 [X, X+H)，交错幂集计数和等于其中恰有一种 p + 2^j（1 ≤ j ≤ log_2(X+H)）表示的奇数个数。
-- child 1 en: Combinatorial inversion identity: for any integers X and H, the alternating powerset representation sum equals the number of odd integers in [X, X+H) with a unique representation p + 2^j (1 <= j <= log_2(X+H)).
-- child 2 zh: 长/中短窗区（Guth-Maynard 区域 X^3 ≤ H^5）：当 X^(3/5) ≤ H ≤ X 时，上述唯一表示奇数个数至少为 c₁·H。
-- child 2 en: Guth-Maynard window regime (X^3 <= H^5): for X^(3/5) <= H <= X, the count of uniquely represented odd integers in [X, X+H) is at least c_1 * H.
-- child 3 zh: 亚 BHP 短窗区（X ≤ H^2 且 H^5 < X^3）：当 √X ≤ H < X^(3/5) 时，上述唯一表示奇数个数至少为 c₂·H。
-- child 3 en: Sub-BHP short-window regime (X <= H^2 and H^5 < X^3): for sqrt(X) <= H < X^(3/5), the count of uniquely represented odd integers in [X, X+H) is at least c_2 * H.

theorem Conjectures.Cuts.Cut48dde01408b91b99edae7cf7
    (hEq :
      ∀ (x3 x4 : ℕ),
        have x8 : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x3 + x4));
        have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 (x3 + x4));
        have x10 : ℕ → ℕ := fun (x10 : ℕ) =>
          ∑ x11 ∈ Finset.powersetCard x10 x8,
            have x12 : ℕ := x11.sup fun (x12 : ℕ) => (2 : ℕ) ^ x12;
            {x13 ∈ Finset.range (x3 + x4) | x13 + x12 ∈ x9 ∧ ∀ x14 ∈ x11, Nat.Prime (x13 + (x12 - (2 : ℕ) ^ x14))}.card;
        (∑ x11 ∈ Finset.range x8.card,
          (↑(-1 : ℤ) : ℝ) ^ x11 * (↑(↑(x11 + (1 : ℕ)) : ℤ) : ℝ) * (↑(↑(x10 (x11 + (1 : ℕ))) : ℤ) : ℝ)) =
          (↑{n ∈ x9 | {j ∈ x8 | Nat.Prime (n - (2 : ℕ) ^ j)}.card = (1 : ℕ)}.card : ℝ))
    (hGuthMaynard :
      ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T : ℕ), ∀ (X H : ℕ),
        T ≤ X → X ^ (3 : ℕ) ≤ H ^ (5 : ℕ) → H ≤ X →
        have B : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (X + H));
        have U : Finset ℕ := Finset.filter Odd (Finset.Ico X (X + H));
        c * (↑H : ℝ) ≤ (↑{n ∈ U | {j ∈ B | Nat.Prime (n - (2 : ℕ) ^ j)}.card = (1 : ℕ)}.card : ℝ))
    (hShort :
      ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T : ℕ), ∀ (X H : ℕ),
        T ≤ X → X ≤ H ^ (2 : ℕ) → H ^ (5 : ℕ) < X ^ (3 : ℕ) → H ≤ X →
        have B : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (X + H));
        have U : Finset ℕ := Finset.filter Odd (Finset.Ico X (X + H));
        c * (↑H : ℝ) ≤ (↑{n ∈ U | {j ∈ B | Nat.Prime (n - (2 : ℕ) ^ j)}.card = (1 : ℕ)}.card : ℝ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 x4 : ℕ),         x2 ≤ x3 →           x3 ≤ x4 ^ (2 : ℕ) →             x4 ≤ x3 →               have x8 : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x3 + x4));               have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 (x3 + x4));               have x10 : ℕ → ℕ := fun (x10 : ℕ) =>                 ∑ x11 ∈ Finset.powersetCard x10 x8,                   have x12 : ℕ := x11.sup fun (x12 : ℕ) => (2 : ℕ) ^ x12;                   {x13 ∈ Finset.range (x3 + x4) | x13 + x12 ∈ x9 ∧ ∀ x14 ∈ x11, Nat.Prime (x13 + (x12 - (2 : ℕ) ^ x14))}.card;               x1 * (↑x4 : ℝ) ≤ ∑ x11 ∈ Finset.range x8.card, (↑(-1 : ℤ) : ℝ) ^ x11 * (↑(↑(x11 + (1 : ℕ)) : ℤ) : ℝ) * (↑(↑(x10 (x11 + (1 : ℕ))) : ℤ) : ℝ)) := by
  classical
  dsimp only at hEq hGuthMaynard hShort
  obtain ⟨c₁, hc₁, T₁, hGM⟩ := hGuthMaynard
  obtain ⟨c₂, hc₂, T₂, hSh⟩ := hShort
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max T₁ T₂, ?_⟩
  intro X H hTX hXH2 hHX
  dsimp only
  rw [hEq X H]
  by_cases hreg : X ^ (3 : ℕ) ≤ H ^ (5 : ℕ)
  · have h1 := hGM X H (le_trans (le_max_left _ _) hTX) hreg hHX
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) h1
  · have h2 := hSh X H (le_trans (le_max_right _ _) hTX) hXH2 (Nat.lt_of_not_ge hreg) hHX
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) h2
