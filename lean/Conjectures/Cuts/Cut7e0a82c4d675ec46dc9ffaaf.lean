import Mathlib

-- child 1 en: In the frozen short windows, power-savingly few admissible even n have at most twice (sqrtFloor n + 1)(logFloor2 n + 1) ordered prime-power pairs.
-- child 1 zh: 在给定短区间中，统计有序素数幂对数不超过两倍整数平方根加一与整数二进对数加一之积的偶数，要求其数量有幂节省。
-- child 2 en: Up to n, the number of composite prime powers is at most (sqrtFloor n + 1)(logFloor2 n + 1), by counting possible bases and exponents.
-- child 2 zh: 不超过 n 的合数素数幂个数至多为整数平方根加一与整数二进对数加一的乘积，可按底数和指数计数。

theorem Conjectures.Cuts.Cut7e0a82c4d675ec46dc9ffaaf
    (hWindow : ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X →
        (X : ℝ) ^ (7 / 120 + ε) < (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) →
        (((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
          ((Finset.range (n+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (n-p))).card ≤
            2 * ((Nat.sqrt n + 1) * (Nat.log 2 n + 1)))).card : ℝ) ≤ C * (H : ℝ) ^ (1-δ))
    (hPowers : ∀ n : ℕ,
      ((Finset.range (n+1)).filter (fun p => IsPrimePow p ∧ ¬ Nat.Prime p)).card ≤
        (Nat.sqrt n + 1) * (Nat.log 2 n + 1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro ε hε
  obtain ⟨δ, C, hδ, hd, hC, N, h⟩ := hWindow ε hε
  refine ⟨δ, C, hδ, hd, hC, N, ?_⟩
  intro X H hX hHX hlo hhi
  apply le_trans _ (h X H hX hHX hlo hhi)
  exact_mod_cast (Finset.card_le_card (by
    intro n hn
    obtain ⟨hnI, hfour, heven, hmiss⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnI, hfour, heven, ?_⟩
    let D := (Finset.range (n+1)).filter (fun p => IsPrimePow p ∧ ¬ Nat.Prime p)
    have cover : (Finset.range (n+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (n-p)) ⊆
        D ∪ D.image (fun q => n-q) := by
      intro p hp
      obtain ⟨hpR, hpP, hqP⟩ := Finset.mem_filter.mp hp
      by_cases hprime : Nat.Prime p
      · have hq : ¬ Nat.Prime (n-p) := fun hq => hmiss p hpR ⟨hprime, hq⟩
        have hp_le : p ≤ n := by simpa using Finset.mem_range.mp hpR
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨n-p, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hqP, hq⟩, by omega⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, hpP, hprime⟩)
    have hcount := Finset.card_le_card cover
    have hUnion := Finset.card_union_le D (D.image (fun q => n-q))
    have hImage : (D.image (fun q => n-q)).card ≤ D.card := Finset.card_image_le
    have hD : D.card ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := hPowers n
    omega))
