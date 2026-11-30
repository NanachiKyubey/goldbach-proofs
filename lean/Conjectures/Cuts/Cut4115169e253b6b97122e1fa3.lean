import Mathlib

-- child 1 zh: 起点为零的短窗内，双陈型表示计数满足 c * (欧拉局部因子) * b / log^2 n 的下界。
-- child 1 en: Zero-start short-window lower bound for two-Chen representations with the Euler local factor and no singular-series constant.
-- child 2 zh: 奇异级数常数（欧拉无穷乘积）为正且不超过 2。
-- child 2 en: The singular-series constant (Euler infinite product) is positive and at most 2.

theorem Conjectures.Cuts.Cut4115169e253b6b97122e1fa3
    (h₁ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → Even n →
      ∀ (a b : ℕ), 2 * a ≤ n → a + b ≤ n → (n : ℝ) ^ (817 / 1000 : ℝ) ≤ (b : ℝ) → a = 0 →
        let P : ℝ := ∏ p ∈ n.primeFactors, if (2 : ℕ) < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
        c₁ * P * (b : ℝ) / Real.log (n : ℝ) ^ (2 : ℕ) ≤
          (((Finset.Icc a (a + b)).filter
            (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (n - p) ∨ Nat.Prime (n - p).minFac ∧
              Nat.Prime ((n - p) / (n - p).minFac)))).card : ℝ))
    (h₂ : let S : ℝ := ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)
      0 < S ∧ S ≤ 2)
    : (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (Nat.Prime (x4 - x13) ∨ Nat.Prime (x4 - x13).minFac ∧ Nat.Prime ((x4 - x13) / (x4 - x13).minFac))};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  classical
  dsimp only
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := h₁
  dsimp only at h₂
  obtain ⟨hx1pos, hx1le⟩ := h₂
  refine ⟨c₁ / 2, by positivity, max N₁ 2, ?_⟩
  intro n a b hn hev h2a hab hbig ha
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ 2) hn
  rw [Finset.prod_filter]
  set X1 : ℝ := ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
      (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ) with hX1def
  set P : ℝ := ∏ p ∈ n.primeFactors, if (2 : ℕ) < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 with hPdef
  have h := hN₁ n hn1 hev a b h2a hab hbig ha
  dsimp only at h
  rw [div_eq_mul_inv] at h ⊢
  have hL : 0 ≤ (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hPnn : 0 ≤ P := by
    rw [hPdef]
    apply Finset.prod_nonneg
    intro p hp
    split_ifs with h2p
    · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2p
      apply div_nonneg <;> linarith
    · norm_num
  have hbase : 0 ≤ c₁ * P * (b : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc₁) hPnn) (Nat.cast_nonneg b)) hL
  have hXinv : X1 * 2⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    linarith
  calc c₁ * 2⁻¹ * X1 * P * (b : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹
      = (X1 * 2⁻¹) * (c₁ * P * (b : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹) := by ring
    _ ≤ 1 * (c₁ * P * (b : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹) :=
        mul_le_mul_of_nonneg_right hXinv hbase
    _ = c₁ * P * (b : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ))⁻¹ := one_mul _
    _ ≤ _ := h
