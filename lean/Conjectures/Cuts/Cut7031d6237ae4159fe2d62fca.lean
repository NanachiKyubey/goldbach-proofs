import Mathlib

-- 三路拆分：把区块序号 x7 的取值范围 X 到 8X 分为低、中、高三段，
-- 每段给一条独立的闭合计数界，再取公共的 epsilon 与起点做粘合。
-- child 1 zh: 区块序号 x7 满足 X 不大于 x7 且 x7 不大于 2X 时的双陈例外计数界
-- child 1 en: exception count bound for block indices x7 with X <= x7 <= 2X
-- child 2 zh: 区块序号 x7 满足 2X 不大于 x7 且 x7 不大于 4X 时的双陈例外计数界
-- child 2 en: exception count bound for block indices x7 with 2X <= x7 <= 4X
-- child 3 zh: 区块序号 x7 满足 4X 不大于 x7 且 x7 不大于 8X 时的双陈例外计数界
-- child 3 en: exception count bound for block indices x7 with 4X <= x7 <= 8X

theorem Conjectures.Cuts.Cut7031d6237ae4159fe2d62fca (h₁ : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (2 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))) (h₂ : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), (2 : ℕ) * x5 ≤ x7 → x7 ≤ (4 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))) (h₃ : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), (4 : ℕ) * x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3))) : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  dsimp only at h₁ h₂ h₃ ⊢
  obtain ⟨e1, he1p, he1l, N1, hN1⟩ := h₁
  obtain ⟨e2, he2p, he2l, N2, hN2⟩ := h₂
  obtain ⟨e3, he3p, he3l, N3, hN3⟩ := h₃
  have he1 : min (min e1 e2) e3 ≤ e1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have he2 : min (min e1 e2) e3 ≤ e2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have he3 : min (min e1 e2) e3 ≤ e3 := min_le_right _ _
  refine ⟨min (min e1 e2) e3, lt_min (lt_min he1p he2p) he3p, ?_, max (max N1 N2) N3 + 1, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) he1l)
  · intro X hX k hk1 hk8
    have hN1X : N1 ≤ X := by omega
    have hN2X : N2 ≤ X := by omega
    have hN3X : N3 ≤ X := by omega
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      have h : 1 ≤ X := by omega
      exact_mod_cast h
    by_cases hk2 : k ≤ 2 * X
    · exact le_trans (hN1 X hN1X k hk1 hk2) (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    · have hk2' : 2 * X < k := not_le.mp hk2
      by_cases hk4 : k ≤ 4 * X
      · exact le_trans (hN2 X hN2X k (by omega) hk4) (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
      · have hk4' : 4 * X < k := not_le.mp hk4
        exact le_trans (hN3 X hN3X k (by omega) hk8) (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
