import Mathlib

-- child 1 zh: 对任意 ε > 0 及充分大的 X，二进区间 (X, 2X] 上差 2 与差 4 的非双素数对冯·曼戈尔特污染和合计不超过 ε X。
-- child 1 en: For every ε > 0 and sufficiently large X, the combined non-prime-pair von Mangoldt contamination for gaps 2 and 4 over (X, 2X] is at most ε X.
-- child 2 zh: 存在固定常数 c > 0，使在任意大的二进区间 (X, 2X] 上，差 2 与差 4 的全冯·曼戈尔特相关和合计严格超过 c X。
-- child 2 en: There exists a fixed constant c > 0 such that the combined gap-2 and gap-4 von Mangoldt correlation exceeds c X on arbitrarily large dyadic intervals (X, 2X].

theorem Conjectures.Cuts.Cutda43428982a9c838ce06c029
    (h₁ : ∀ ε : ℝ, (0 : ℝ) < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ n ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime n ∧ Nat.Prime (n + 2)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) +
      (∑ n ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime n ∧ Nat.Prime (n + 4)),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4)) ≤ ε * (X : ℝ))
    (h₂ : ∃ c : ℝ, (0 : ℝ) < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
      c * (X : ℝ) <
        (∑ n ∈ Finset.Ioc X (2 * X),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) +
        (∑ n ∈ Finset.Ioc X (2 * X),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4))) : (∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime) := by
  rcases h₂ with ⟨c, hc, hsurplus⟩
  obtain ⟨X₀, herr⟩ := h₁ c hc
  intro B
  obtain ⟨X, hX, hgt⟩ := hsurplus (max B X₀)
  have hB : B ≤ X := le_trans (le_max_left B X₀) hX
  have hX0 : X₀ ≤ X := le_trans (le_max_right B X₀) hX
  have hnonprime := herr X hX0
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (Finset.Ioc X (2 * X))
    (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))
    (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2))
  have hsplit4 := Finset.sum_filter_add_sum_filter_not (Finset.Ioc X (2 * X))
    (fun n => Nat.Prime n ∧ Nat.Prime (n + 4))
    (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4))
  have hpositive :
      0 < (∑ n ∈ Finset.Ioc X (2 * X) with Nat.Prime n ∧ Nat.Prime (n + 2),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) ∨
      0 < (∑ n ∈ Finset.Ioc X (2 * X) with Nat.Prime n ∧ Nat.Prime (n + 4),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 4)) := by
    by_contra h
    push_neg at h
    linarith only [hsplit2, hsplit4, hgt, hnonprime, h.1, h.2]
  rcases hpositive with h2 | h4
  · obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h2)
    obtain ⟨hnI, hpn, hpn2⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Ioc.mp hnI).1
    exact ⟨n, n + 2, by omega, by omega, by omega, hpn, hpn2⟩
  · obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h4)
    obtain ⟨hnI, hpn, hpn4⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Ioc.mp hnI).1
    exact ⟨n, n + 4, by omega, by omega, by omega, hpn, hpn4⟩
