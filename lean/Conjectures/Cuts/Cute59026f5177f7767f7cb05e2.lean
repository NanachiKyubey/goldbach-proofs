import Mathlib

/-!
# Conjectures.Cuts.Cute59026f5177f7767f7cb05e2

## 命题（父）
短窗口（X^(7/120+ε) ≤ H < √X）上的哥德巴赫例外数幂节省：
对任意 ε > 0，存在 δ > 0 与常数 C，使窗口 Icc (x6 - x7) x6 中的坏偶数
（不存在 x12 - p 为素数的 p < x12）个数被 C * x7^(1 - δ) 控制。

## 子命题
- h₁：同一界，但窗口限制为左半段 Icc (x6 - x7) (x6 - x7 / 2)。
- h₂：同一界，但窗口限制为右半段 Icc (x6 - x7 / 2 + 1) x6。

两半互不重叠且父窗口是它们的并，故坏偶数集是两半坏集之并；
用基数并集次可加性相加，再取 δ = min δ₁ δ₂ 与 C = C₁ + C₂ 即得父命题。
两个子命题都不是父命题的弱化：各自仍需对半窗证明同样的幂节省。
-/
theorem Conjectures.Cuts.Cute59026f5177f7767f7cb05e2
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) := by
  intros x1 hx1
  obtain ⟨x3L, x4L, h3L0, h3L1, h4L0, x5L, hNL⟩ := h₁ x1 hx1
  obtain ⟨x3R, x4R, h3R0, h3R1, h4R0, x5R, hNR⟩ := h₂ x1 hx1
  refine ⟨min x3L x3R, x4L + x4R, lt_min h3L0 h3R0,
    lt_of_le_of_lt (min_le_left x3L x3R) h3L1, (add_pos h4L0 h4R0),
    max (max x5L x5R) 2, ?_⟩
  intros x6 x7 h6 h76 hlow hhigh
  have h6L : x5L ≤ x6 :=
    le_trans (le_trans (le_max_left x5L x5R) (le_max_left (max x5L x5R) 2)) h6
  have h6R : x5R ≤ x6 :=
    le_trans (le_trans (le_max_right x5L x5R) (le_max_left (max x5L x5R) 2)) h6
  have hbL := hNL x6 x7 h6L h76 hlow hhigh
  have hbR := hNR x6 x7 h6R h76 hlow hhigh
  have hx7ge1 : (1 : ℝ) ≤ (↑x7 : ℝ) := by
    have hx6ge2 : 2 ≤ x6 := le_trans (le_max_right (max x5L x5R) 2) h6
    have hx6ge1 : (1 : ℝ) ≤ (↑x6 : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hx6ge2
    have hone : (1 : ℝ) ≤ (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) :=
      Real.one_le_rpow hx6ge1 (by linarith)
    linarith
  let P : ℕ → Prop := fun x12 => Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card
  have hsub : (Finset.Icc (x6 - x7) x6).filter P ⊆
      (Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P ∪
        (Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P := by
    intros n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
    obtain ⟨⟨h1, h2⟩, hp⟩ := hn
    by_cases hle : n ≤ x6 - x7 / 2
    · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hcard : (((Finset.Icc (x6 - x7) x6).filter P).card : ℕ) ≤ (((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P) ∪ ((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)).card := Finset.card_le_card hsub
  have hunion : (((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P) ∪ ((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)).card ≤ (((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P)).card + (((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)).card :=
    Finset.card_union_le ((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P) ((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)
  have hc1 : (↑(((Finset.Icc (x6 - x7) x6).filter P).card) : ℝ) ≤ (↑((((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P) ∪ ((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)).card) : ℝ) := by
    exact_mod_cast hcard
  have hc2 : (↑((((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P) ∪ ((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P)).card) : ℝ) ≤ (↑(((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P).card) : ℝ) + (↑(((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P).card) : ℝ) := by
    exact_mod_cast hunion
  have bL : (↑(((Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ))).filter P).card) : ℝ) ≤ x4L * (↑x7 : ℝ) ^ ((1 : ℝ) - x3L) := hbL
  have bR : (↑(((Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6).filter P).card) : ℝ) ≤ x4R * (↑x7 : ℝ) ^ ((1 : ℝ) - x3R) := hbR
  have eL : (↑x7 : ℝ) ^ ((1 : ℝ) - x3L) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) :=
    Real.rpow_le_rpow_of_exponent_le hx7ge1 (by linarith [min_le_left x3L x3R])
  have eR : (↑x7 : ℝ) ^ ((1 : ℝ) - x3R) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) :=
    Real.rpow_le_rpow_of_exponent_le hx7ge1 (by linarith [min_le_right x3L x3R])
  have mL : x4L * (↑x7 : ℝ) ^ ((1 : ℝ) - x3L) ≤
      x4L * (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) :=
    mul_le_mul_of_nonneg_left eL (le_of_lt h4L0)
  have mR : x4R * (↑x7 : ℝ) ^ ((1 : ℝ) - x3R) ≤
      x4R * (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) :=
    mul_le_mul_of_nonneg_left eR (le_of_lt h4R0)
  have hring : x4L * (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) +
      x4R * (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) =
      (x4L + x4R) * (↑x7 : ℝ) ^ ((1 : ℝ) - min x3L x3R) := by ring
  linarith [hc1, hc2, bL, bR, mL, mR, hring]
