import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 当 X ≥ 16 时，严格短窗 (X, 51X/50) 内所有孪生素数对的冯·曼戈尔特乘积和不超过对数乘以 4 (log X)^2。
-- child 1 en: For X ≥ 16, the twin-prime von Mangoldt weight over the strict short window (X, 51X/50) is at most 4 (log X)^2 times the twin-pair count.
-- child 2 zh: 严格短窗 (X, 51X/50) 内孪生素数对的冯·曼戈尔特加权和最终至少为 c X。
-- child 2 en: In the strict short window (X, 51X/50), the twin-prime von Mangoldt weight is eventually at least c X.

theorem Conjectures.Cuts.Cut4ada184741274c65ace51e0d
    (h₁ : ∀ X : ℕ, 16 ≤ X →
      (∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X ∧ Nat.Prime n ∧ Nat.Prime (n + 2),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) ≤
      ({n ∈ Finset.range (2 * X + 1) | X < n ∧ 50 * n < 51 * X ∧ Nat.Prime n ∧ Nat.Prime (n + 2)}.card : ℝ) *
        (4 * Real.log (X : ℝ) ^ 2))
    (h₂ : ∃ c : ℝ, (0 : ℝ) < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤
        ∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X ∧ Nat.Prime n ∧ Nat.Prime (n + 2),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  rcases h₂ with ⟨c, hc, X₀, hweight⟩
  refine ⟨c / 4, by linarith, max 16 X₀, fun X hX => ?_⟩
  have h16 : 16 ≤ X := le_trans (le_max_left 16 X₀) hX
  have hX0 : X₀ ≤ X := le_trans (le_max_right 16 X₀) hX
  have hlog_pos : 0 < Real.log (X : ℝ) := by
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    exact Real.log_pos hX1
  have hlog2_pos : 0 < Real.log (X : ℝ) ^ 2 := pow_pos hlog_pos 2
  have hchain : c * (X : ℝ) ≤
      ({n ∈ Finset.range (2 * X + 1) | X < n ∧ 50 * n < 51 * X ∧ Nat.Prime n ∧ Nat.Prime (n + 2)}.card : ℝ) *
        (4 * Real.log (X : ℝ) ^ 2) := le_trans (hweight X hX0) (h₁ X h16)
  rw [div_le_iff₀ hlog2_pos]
  linarith
