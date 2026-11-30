import Mathlib

-- child 1 zh: 对任意 ε > 0 及充分大的 N，一致于所有 s ≤ N，非双素数对的冯·曼戈尔特乘积和不超过 ε N。
-- child 1 en: For every ε > 0 and sufficiently large N, uniformly over all s ≤ N, the non-prime-pair von Mangoldt correlation sum is at most ε N.
-- child 2 zh: 存在常数 c > 0 与起点 N₀，使每个充分大的偶数 N 都存在五个 2 的幂次和 s ≤ N，其全冯·曼戈尔特相关和严格大于 c N。
-- child 2 en: There exist c > 0 and N₀ such that every even N ≥ N₀ has a sum s ≤ N of five powers of two whose full von Mangoldt correlation exceeds c N.

theorem Conjectures.Cuts.Cutec62fca5e64036510a2b5cde
    (h₁ : ∀ ε : ℝ, (0 : ℝ) < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : ℕ, s ≤ N →
      (∑ a ∈ Finset.range (N - s + 1) with ¬(Nat.Prime a ∧ Nat.Prime (N - s - a)),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - s - a)) ≤ ε * (N : ℝ))
    (h₂ : ∃ c : ℝ, (0 : ℝ) < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ k : Fin 5 → ℕ, (∑ i : Fin 5, (2 : ℕ) ^ (k i + 1)) ≤ N ∧
        c * (N : ℝ) <
          ∑ a ∈ Finset.range (N - (∑ i : Fin 5, (2 : ℕ) ^ (k i + 1)) + 1),
            ArithmeticFunction.vonMangoldt a *
              ArithmeticFunction.vonMangoldt (N - (∑ i : Fin 5, (2 : ℕ) ^ (k i + 1)) - a)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  rcases h₂ with ⟨c, hc, N₂, hmain⟩
  obtain ⟨N₁, herr⟩ := h₁ c hc
  refine ⟨max N₁ N₂, fun N hN hEven => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right N₁ N₂) hN
  obtain ⟨k, hsle, hgt⟩ := hmain N hN2 hEven
  set s : ℕ := ∑ i : Fin 5, (2 : ℕ) ^ (k i + 1)
  have hnonprime := herr N hN1 s hsle
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.range (N - s + 1))
    (fun a => Nat.Prime a ∧ Nat.Prime (N - s - a))
    (fun a => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - s - a))
  have hpos :
      0 < ∑ a ∈ (Finset.range (N - s + 1)).filter
        (fun a => Nat.Prime a ∧ Nat.Prime (N - s - a)),
          ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - s - a) := by
    linarith only [hsplit, hgt, hnonprime]
  obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  obtain ⟨ha_range, hpa, hpb⟩ := Finset.mem_filter.mp ha
  have ha_le : a ≤ N - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_range)
  by_cases hab : a ≤ N - s - a
  · refine ⟨a, N - s - a, hpa, hpb, k, ?_, hab⟩
    change N = a + (N - s - a) + s
    omega
  · refine ⟨N - s - a, a, hpb, hpa, k, ?_, by omega⟩
    change N = (N - s - a) + a + s
    omega
