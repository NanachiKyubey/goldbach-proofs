import Mathlib

-- child 1 zh: 有界段：存在节省指数与起点，使倍增窗上多项式平方的零系数目标个数在起点到 1000 之间受 x5 的 1 减指数次幂控制。
-- child 1 en: Bounded window: an exponent saving and a start point make the vanishing-coefficient count on each dyadic window controlled by x5 to the power one minus the saving, up to 1000.
-- child 2 zh: 尾部：同一控制对大于 1000 的全部 x5 成立。
-- child 2 en: Tail: the same control holds for every x5 above 1000.

theorem Conjectures.Cuts.Cut25576cc0a5f25df542dd1a6f
    (h₁ : let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5, x4 ≤ x5 → x5 ≤ (1000 : ℕ) → (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5, x4 ≤ x5 → (1000 : ℕ) < x5 → (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) :
    (let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨d₁, hd₁₀, hd₁₁, M₁, hM₁⟩ := h₁
  obtain ⟨d₂, hd₂₀, hd₂₁, M₂, hM₂⟩ := h₂
  refine ⟨min d₁ d₂, lt_min hd₁₀ hd₂₀, lt_of_le_of_lt (min_le_left _ _) hd₁₁, M₁ + M₂ + 1, ?_⟩
  intro x5 hx5
  have hM1x : M₁ ≤ x5 := by omega
  have hM2x : M₂ ≤ x5 := by omega
  have hx1 : 1 ≤ x5 := by omega
  have hbase : (1 : ℝ) ≤ (↑x5 : ℝ) := by exact_mod_cast hx1
  by_cases hle : x5 ≤ 1000
  · have hb := hM₁ x5 hM1x hle
    have he : (↑x5 : ℝ) ^ ((1 : ℝ) - d₁) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - min d₁ d₂) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith [min_le_left d₁ d₂])
    exact le_trans hb he
  · have hb := hM₂ x5 hM2x (by omega)
    have he : (↑x5 : ℝ) ^ ((1 : ℝ) - d₂) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - min d₁ d₂) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith [min_le_right d₁ d₂])
    exact le_trans hb he
