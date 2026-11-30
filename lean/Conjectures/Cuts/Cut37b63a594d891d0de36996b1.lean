import Mathlib

-- child 1 zh: 零占优情形：布尔矩阵中 0 的个数不少于一半时，存在同值 0 的大矩形，
--             其面积达到 2 的常数乘秩的 49999/100000 次方所允许的下界。
-- child 1 en: Zero-majority case: when at least half the entries are 0, there is a large
--             all-zero rectangle whose area meets the bound allowed by 2 to the constant
--             times rank to the 49999 over 100000 power.
-- child 2 zh: 一占优情形：0 的个数不足一半（即 1 为多数色）时，存在同值 1 的大矩形，
--             其面积达到同一尺度的下界。
-- child 2 en: One-majority case: when fewer than half the entries are 0, the colour 1
--             is the majority and there is a large all-one rectangle meeting the same
--             area bound.

theorem Conjectures.Cuts.Cut37b63a594d891d0de36996b1
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → 2 * (∑ x8 : Fin x2, ∑ x9 : Fin x3, x4 x8 x9) ≤ (↑x2 : ℝ) * (↑x3 : ℝ) → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = (0 : ℝ)) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → (↑x2 : ℝ) * (↑x3 : ℝ) < 2 * (∑ x8 : Fin x2, ∑ x9 : Fin x3, x4 x8 x9) → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = (1 : ℝ)) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  intro x2 x3 x4 hx2 hx2big hx3 hb hr hrk
  have hnn : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  have monoExp : ∀ (c c' : ℝ), c ≤ c' →
      Real.rpow (2 : ℝ) (c * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (c' * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro c c' hcc
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hcc hnn)
  have finish : ∀ (c : ℝ), c ≤ max c₁ c₂ → ∀ (A : Finset (Fin x2)) (B : Finset (Fin x3)) (v : ℝ),
      (∀ i ∈ A, ∀ j ∈ B, x4 i j = v) →
      (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑A.card : ℝ) * (↑B.card : ℝ) *
        Real.rpow (2 : ℝ) (c * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) →
      ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ),
        (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) *
          Real.rpow (2 : ℝ) (max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro c hc A B v hAB hbound
    refine ⟨A, B, v, hAB, ?_⟩
    refine le_trans hbound ?_
    exact mul_le_mul_of_nonneg_left (monoExp c (max c₁ c₂) hc) (by positivity)
  by_cases hd : 2 * (∑ i : Fin x2, ∑ j : Fin x3, x4 i j) ≤ (↑x2 : ℝ) * (↑x3 : ℝ)
  · obtain ⟨A, B, hAB, hbound⟩ := H₁ x2 x3 x4 hx2 hx2big hx3 hb hr hrk hd
    exact finish c₁ (le_max_left c₁ c₂) A B 0 hAB hbound
  · obtain ⟨A, B, hAB, hbound⟩ := H₂ x2 x3 x4 hx2 hx2big hx3 hb hr hrk (lt_of_not_ge hd)
    exact finish c₂ (le_max_right c₁ c₂) A B 1 hAB hbound
