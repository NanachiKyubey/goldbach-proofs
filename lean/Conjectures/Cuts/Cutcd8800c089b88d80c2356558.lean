import Mathlib

-- child 1 zh: 大窗：在父题条件下另设 X^9 ≤ H^10（即 H ≥ X^0.9）时，[X, X+H] 中模 6 余 4 且不是两素数之和的 n 至多 (1/2)·H^(1-δ)。可由二进位移例外集界 E([X,2X])^5 ≤ (X+2)^4（BinaryShiftExceptionUnion）推出。
-- child 1 en: Large window: under the parent hypotheses plus X^9 <= H^10 (H >= X^0.9), the n in [X, X+H] with n = 4 mod 6 that are not a sum of two primes number at most (1/2) H^(1-delta). Follows from the dyadic shifted-exception bound E([X,2X])^5 <= (X+2)^4 (BinaryShiftExceptionUnion).
-- child 2 zh: 小窗：在父题条件下另设 H^10 < X^9（即 √X ≤ H < X^0.9）时的同一结论，这是真正的短区间剩余问题。
-- child 2 en: Small window: the same conclusion when H^10 < X^9 (sqrt X <= H < X^0.9), the genuine short-interval remainder.
-- 合并：两支各给出 δ 与 X₀，取 min δ 与 max(X₀, 1)；H ≥ 1 时 H^(1-δ) 随 δ 减小而增大。
-- Combine: take the min of the two deltas and the max of the thresholds and 1; for H >= 1, H^(1-delta) grows as delta shrinks.

theorem Conjectures.Cuts.Cutcd8800c089b88d80c2356558 (h₁ : have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → x5 ^ (9 : ℕ) ≤ x7 ^ (10 : ℕ) → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) (h₂ : have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → x7 ^ (10 : ℕ) < x5 ^ (9 : ℕ) → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) : (have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) := by
  intro P inst
  obtain ⟨d₁, hd₁, hd₁', N₁, hN₁⟩ := @h₁ inst
  obtain ⟨d₂, hd₂, hd₂', N₂, hN₂⟩ := @h₂ inst
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans_lt hd₁', max (max N₁ N₂) 1, ?_⟩
  intro X hX H hXH hHX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ H := by
      rcases Nat.eq_zero_or_pos H with h | h
      · subst h; simp at hXH; omega
      · exact h
    exact_mod_cast this
  by_cases hc : X ^ 9 ≤ H ^ 10
  · have hb := hN₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX) H hXH hHX hc
    refine hb.trans ?_
    gcongr
    exact min_le_left d₁ d₂
  · have hb := hN₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) H hXH hHX (lt_of_not_ge hc)
    refine hb.trans ?_
    gcongr
    exact min_le_right d₁ d₂
