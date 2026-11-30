import Mathlib

-- child 1 zh: 对任意 ε > 0 及充分大的 X，在 6k-1、6k+1 与 6k+1、6k+5 两条模 6 轨道上的非双素数对冯·曼戈尔特污染和合计不超过 ε X。
-- child 1 en: For every ε > 0 and sufficiently large X, the combined non-prime-pair von Mangoldt contamination along (6k-1, 6k+1) and (6k+1, 6k+5) over k in (X, 2X] is at most ε X.
-- child 2 zh: 存在固定常数 c > 0，使在任意大的二进区间上 (6k-1, 6k+1) 与 (6k+1, 6k+5) 的全冯·曼戈尔特相关和合计严格超过 c X。
-- child 2 en: There exists c > 0 such that the combined von Mangoldt correlation along (6k-1, 6k+1) and (6k+1, 6k+5) exceeds c X on arbitrarily large dyadic intervals.

theorem Conjectures.Cuts.Cut533fb3c09eebd844fea9044f
    (h₁ : ∀ ε : ℝ, (0 : ℝ) < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ k ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)),
        ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) +
      (∑ k ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime (6 * k + 1) ∧ Nat.Prime (6 * k + 5)),
        ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) ≤ ε * (X : ℝ))
    (h₂ : ∃ c : ℝ, (0 : ℝ) < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
      c * (X : ℝ) <
        (∑ k ∈ Finset.Ioc X (2 * X),
          ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) +
        (∑ k ∈ Finset.Ioc X (2 * X),
          ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5))) : (∀ (x1 : ℕ), (1000000 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4) := by
  rcases h₂ with ⟨c, hc, hsurplus⟩
  obtain ⟨X₀, herr⟩ := h₁ c hc
  intro B hB1M
  obtain ⟨X, hX, hgt⟩ := hsurplus (max B X₀)
  have hB : B ≤ X := le_trans (le_max_left B X₀) hX
  have hX0 : X₀ ≤ X := le_trans (le_max_right B X₀) hX
  have hnonprime := herr X hX0
  have hsplit1 :
      (∑ k ∈ Finset.Ioc X (2 * X) with (Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)),
        ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) +
      (∑ k ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)),
        ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) =
      (∑ k ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) := by
    apply Finset.sum_filter_add_sum_filter_not
  have hsplit2 :
      (∑ k ∈ Finset.Ioc X (2 * X) with (Nat.Prime (6 * k + 1) ∧ Nat.Prime (6 * k + 5)),
        ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) +
      (∑ k ∈ Finset.Ioc X (2 * X) with ¬(Nat.Prime (6 * k + 1) ∧ Nat.Prime (6 * k + 5)),
        ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) =
      (∑ k ∈ Finset.Ioc X (2 * X),
        ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) := by
    apply Finset.sum_filter_add_sum_filter_not
  have hprime :
      0 < (∑ k ∈ Finset.Ioc X (2 * X) with (Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)),
        ArithmeticFunction.vonMangoldt (6 * k - 1) * ArithmeticFunction.vonMangoldt (6 * k + 1)) ∨
      0 < (∑ k ∈ Finset.Ioc X (2 * X) with (Nat.Prime (6 * k + 1) ∧ Nat.Prime (6 * k + 5)),
        ArithmeticFunction.vonMangoldt (6 * k + 1) * ArithmeticFunction.vonMangoldt (6 * k + 5)) := by
    by_contra h
    push_neg at h
    linarith only [hsplit1, hsplit2, hgt, hnonprime, h.1, h.2]
  rcases hprime with h1 | h2
  · obtain ⟨k, hk, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h1)
    obtain ⟨hkI, hp1, hp2⟩ := Finset.mem_filter.mp hk
    have hkX := (Finset.mem_Ioc.mp hkI).1
    exact ⟨6 * k - 1, 6 * k + 1, by omega, by omega, by omega, hp1, hp2⟩
  · obtain ⟨k, hk, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h2)
    obtain ⟨hkI, hp1, hp2⟩ := Finset.mem_filter.mp hk
    have hkX := (Finset.mem_Ioc.mp hkI).1
    exact ⟨6 * k + 1, 6 * k + 5, by omega, by omega, by omega, hp1, hp2⟩
