import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对任意 ε > 0 及充分大的 X，严格短窗 (X, 51X/50) 内非双素数对的冯·曼戈尔特污染和不超过 ε X。
-- child 1 en: For every ε > 0 and sufficiently large X, the non-prime-pair von Mangoldt contamination over the strict short window (X, 51X/50) is at most ε X.
-- child 2 zh: 在严格短窗 (X, 51X/50) 内，全冯·曼戈尔特孪生相关和最终至少为 c X。
-- child 2 en: In the strict short window (X, 51X/50), the full von Mangoldt twin correlation is eventually at least c X.

theorem Conjectures.Cuts.Cutacdafce618a2540f452dd933
    (h₁ : ∀ ε : ℝ, (0 : ℝ) < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X ∧ ¬(Nat.Prime n ∧ Nat.Prime (n + 2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) ≤ ε * (X : ℝ))
    (h₂ : ∃ c : ℝ, (0 : ℝ) < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤
        ∑ n ∈ Finset.range (2 * X + 1) with X < n ∧ 50 * n < 51 * X,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) with x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ)), ArithmeticFunction.vonMangoldt x5 * ArithmeticFunction.vonMangoldt (x5 + (2 : ℕ))) := by
  rcases h₂ with ⟨c, hc, X₂, hfull⟩
  obtain ⟨X₁, herr⟩ := h₁ (c / 2) (half_pos hc)
  refine ⟨c / 2, half_pos hc, max X₁ X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left X₁ X₂) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_right X₁ X₂) hX
  let W : Finset ℕ := (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X)
  have hsplit := Finset.sum_filter_add_sum_filter_not W
    (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))
    (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2))
  have hW1 : W.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + 2)) =
      (Finset.range (2 * X + 1)).filter
        (fun n => X < n ∧ 50 * n < 51 * X ∧ Nat.Prime n ∧ Nat.Prime (n + 2)) := by
    ext n
    simp only [W, Finset.mem_filter, and_assoc]
  have hW2 : W.filter (fun n => ¬(Nat.Prime n ∧ Nat.Prime (n + 2))) =
      (Finset.range (2 * X + 1)).filter
        (fun n => X < n ∧ 50 * n < 51 * X ∧ ¬(Nat.Prime n ∧ Nat.Prime (n + 2))) := by
    ext n
    simp only [W, Finset.mem_filter, and_assoc]
  rw [hW1, hW2] at hsplit
  dsimp only [W] at hsplit
  have h1 := herr X hX1
  have h2 := hfull X hX2
  linarith only [hsplit, h1, h2]
