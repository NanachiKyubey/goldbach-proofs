import Mathlib

-- child 1 zh: 尾部的前段 k = 2：完整区间解析核仅取长度 2 的情形。
-- child 1 en: The first segment of the tail, k = 2: the full-range analytic core restricted to length 2.
-- child 2 zh: 尾部后段 k >= 3：同一解析核在更长词上的剩余部分。
-- child 2 en: The remaining segment, k >= 3: the same analytic core on longer words.

theorem Conjectures.Cuts.Cut5e3fef7696daec058bea027f
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → x10 < (3 : ℕ) → ↑{x12 ∈ {x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (3 : ℕ) ≤ x10 → ↑{x12 ∈ {x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ↑{x12 ∈ {x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x9 * ((1 : ℝ) + ↑{x12 ∈ Finset.range (x1 ^ x10) | (∀ x13 < x10, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < x10, x13 + (1 : ℕ) < x10 → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  intro x1 hx1 x3 hx3sub hx3card hx3ge hx3hit
  obtain ⟨d₁, C₁, hd₁, hu₁, hC₁, hb₁⟩ := h₁ x1 hx1 x3 hx3sub hx3card hx3ge hx3hit
  obtain ⟨d₂, C₂, hd₂, hu₂, hC₂, hb₂⟩ := h₂ x1 hx1 x3 hx3sub hx3card hx3ge hx3hit
  refine ⟨min d₁ d₂, C₁ + C₂, lt_min hd₁ hd₂, lt_of_le_of_lt (min_le_left d₁ d₂) hu₁, by linarith, ?_⟩
  intro k hk
  set S : Finset ℕ :=
    (Finset.range (x1 ^ k)).filter (fun x12 => (∀ x13 < k, x12 / x1 ^ x13 % x1 ∈ x3) ∧ ∀ x13 < k, x13 + (1 : ℕ) < k → x12 / x1 ^ x13 % x1 ≠ x12 / x1 ^ (x13 + (1 : ℕ)) % x1) with hS
  have hbase : (1 : ℝ) ≤ 1 + ↑S.card := by
    have h0 : (0 : ℝ) ≤ ↑S.card := Nat.cast_nonneg _
    linarith
  have hCsum : (0 : ℝ) ≤ C₁ + C₂ := by linarith
  have key : ∀ d C : ℝ, C ≤ C₁ + C₂ → 1 - d ≤ 1 - min d₁ d₂ → 0 ≤ C → ↑({x12 ∈ S | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}).card ≤ C * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) → ↑({x12 ∈ S | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}).card ≤ (C₁ + C₂) * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - min d₁ d₂) := by
    intro d C hCle hde hC0 hbnd
    have hA : (0 : ℝ) ≤ ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) := Real.rpow_nonneg (by linarith) _
    have hr : ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) ≤ ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - min d₁ d₂) :=
      Real.rpow_le_rpow_of_exponent_le hbase hde
    have h1 : C * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) ≤ (C₁ + C₂) * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) :=
      mul_le_mul_of_nonneg_right hCle hA
    have h2 : (C₁ + C₂) * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - d) ≤ (C₁ + C₂) * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - min d₁ d₂) :=
      mul_le_mul_of_nonneg_left hr hCsum
    linarith
  by_cases hk3 : k < 3
  · exact key d₁ C₁ (by linarith) (by linarith [min_le_left d₁ d₂]) (le_of_lt hC₁) (hb₁ k hk hk3)
  · exact key d₂ C₂ (by linarith) (by linarith [min_le_right d₁ d₂]) (le_of_lt hC₂) (hb₂ k (by omega))
