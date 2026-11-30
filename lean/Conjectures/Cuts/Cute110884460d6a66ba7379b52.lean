import Mathlib

-- child 1 zh: 零表示部分：二进窗口 Ico (x5/2) (2*x5) 内不能写成两素数之和的偶数个数具有幂节省上界 x3 * x5^(37/50)（经典例外集输入）。
-- child 1 en: Zero-representation part: the even numbers in the dyadic window Ico (x5/2) (2*x5) that are not a sum of two primes are bounded by x3 * x5^(37/50).
-- child 2 zh: 少表示部分：窗口内表示数为正但严格低于主项尺度 x5/(log x5)^2 的偶数个数具有幂节省上界 x3 * x5^(37/50)。
-- child 2 en: Few-representation part: the even numbers in the window whose representation count is positive but strictly below the main-term scale x5/(log x5)^2 are bounded by x3 * x5^(37/50).

theorem Conjectures.Cuts.Cute110884460d6a66ba7379b52
    (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;
      ∃ (x3 : ℝ) (x4 : ℕ), 0 < x3 ∧ ∀ x5 ≥ x4, Odd x5 →
        ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ x1 x8 = 0}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ))
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;
      ∃ (x3 : ℝ) (x4 : ℕ), 0 < x3 ∧ ∀ x5 ≥ x4, Odd x5 →
        ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < x1 x8 ∧
          ↑(x1 x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card;
     ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Odd x5 →
       ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) := by
  classical
  let cnt : ℕ → ℕ := fun k => {x2 ∈ Finset.Icc (2 : ℕ) k | Nat.Prime x2 ∧ Nat.Prime (k - x2)}.card
  obtain ⟨c₁, N₁, hc₁, hN₁⟩ := h₁
  obtain ⟨c₂, N₂, hc₂, hN₂⟩ := h₂
  refine ⟨1, c₁ + c₂, by norm_num, by linarith, max N₁ N₂, ?_⟩
  intro x5 hx5 hodd
  have b₁ : (↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ cnt x8 = 0}.card : ℝ)
      ≤ c₁ * ↑x5 ^ (37 / 50 : ℝ) :=
    hN₁ x5 (le_trans (le_max_left N₁ N₂) hx5) hodd
  have b₂ : (↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < cnt x8 ∧
      ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card : ℝ)
      ≤ c₂ * ↑x5 ^ (37 / 50 : ℝ) :=
    hN₂ x5 (le_trans (le_max_right N₁ N₂) hx5) hodd
  have hsub : {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧
      ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}
      ⊆ {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ cnt x8 = 0} ∪
        {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < cnt x8 ∧
          ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)} := by
    intro x8 hx8
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hx8 ⊢
    obtain ⟨hI, hev, hlt⟩ := hx8
    by_cases h0 : cnt x8 = 0
    · exact Or.inl ⟨hI, hev, h0⟩
    · exact Or.inr ⟨hI, hev, Nat.pos_of_ne_zero h0, hlt⟩
  have hone : ((1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)) = ↑x5 / Real.log ↑x5 ^ (2 : ℕ) := by
    ring
  calc (↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧
        ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card : ℝ)
      ≤ (↑({x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ cnt x8 = 0} ∪
          {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < cnt x8 ∧
            ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ cnt x8 = 0}.card : ℝ) +
          (↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < cnt x8 ∧
            ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card : ℝ) := by
        exact_mod_cast Finset.card_union_le
          {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ cnt x8 = 0}
          {x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ 0 < cnt x8 ∧
            ↑(cnt x8) < (1 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}
    _ ≤ c₁ * ↑x5 ^ (37 / 50 : ℝ) + c₂ * ↑x5 ^ (37 / 50 : ℝ) := by linarith
    _ = (c₁ + c₂) * ↑x5 ^ (37 / 50 : ℝ) := by ring
