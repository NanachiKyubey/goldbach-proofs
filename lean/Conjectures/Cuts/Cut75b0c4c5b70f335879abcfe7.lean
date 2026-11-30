import Mathlib

/-!
# Conjectures.Cuts.Cut75b0c4c5b70f335879abcfe7

## 命题（父）
中心区间 Icc x7 (2 * x7) 中满足下列条件的 x9 个数由 x5 * x7^(1 - x4) 控制：
x9 % 6 = 4，且 n = x9 / 6 没有任何 k < n 使 6k+5, 6(n-1-k)+5, 6(n-1-k)+11 同时为陈素数，
且 n 不满足四重孪生型同时为素数。

## 子命题
- h₁：同一界，但窗口限制为左半段 Icc x7 (x7 + x7 / 2)。
- h₂：同一界，但窗口限制为右半段 Icc (x7 + x7 / 2 + 1) (2 * x7)。

两半不相交且并集为父窗口，故异常集是两半异常集之并，
用基数并集次可加性相加，再取 x4 = min x4L x4R 与 x5 = x5L + x5R 即得父命题。
两个子命题都不是父命题的弱化：各自仍需对半窗口证明同样的幂节省。
-/
theorem Conjectures.Cuts.Cut75b0c4c5b70f335879abcfe7
    (h₁ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 (x7 + x7 / (2 : ℕ)) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc (x7 + x7 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4)) :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, (↑{x9 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x9 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x9 / (6 : ℕ)) = ∅ ∧ ¬x3 (x9 / (6 : ℕ))}.card : ℝ) ≤ x5 * (↑x7 : ℝ) ^ ((1 : ℝ) - x4) := by
  simp only [] at h₁ h₂ ⊢
  obtain ⟨x4L, x5L, h4L0, h4L1, h5L0, x6L, hNL⟩ := h₁
  obtain ⟨x4R, x5R, h4R0, h4R1, h5R0, x6R, hNR⟩ := h₂
  refine ⟨min x4L x4R, x5L + x5R, lt_min h4L0 h4R0,
    lt_of_le_of_lt (min_le_left x4L x4R) h4L1, (add_pos h5L0 h5R0),
    max (max x6L x6R) 1, ?_⟩
  intro x7 h7
  have h7L : x6L ≤ x7 :=
    le_trans (le_trans (le_max_left x6L x6R) (le_max_left (max x6L x6R) 1)) h7
  have h7R : x6R ≤ x7 :=
    le_trans (le_trans (le_max_right x6L x6R) (le_max_left (max x6L x6R) 1)) h7
  let Q : ℕ → Prop := fun x => x % (6 : ℕ) = (4 : ℕ) ∧ {x_1 ∈ Finset.range (x / (6 : ℕ)) | (Nat.Prime ((6 : ℕ) * x_1 + (5 : ℕ)) ∧ ((6 : ℕ) * x_1 + (5 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime ((6 : ℕ) * (x / (6 : ℕ) - (1 : ℕ) - x_1) + (5 : ℕ)) ∧ ((6 : ℕ) * (x / (6 : ℕ) - (1 : ℕ) - x_1) + (5 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x / (6 : ℕ) - (1 : ℕ) - x_1) + (11 : ℕ)) ∧ ((6 : ℕ) * (x / (6 : ℕ) - (1 : ℕ) - x_1) + (11 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)} = ∅ ∧ ¬(Nat.Prime ((6 : ℕ) * (x / (6 : ℕ)) + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x / (6 : ℕ)) + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * (x / (6 : ℕ)) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * (x / (6 : ℕ)) + (3 : ℕ)))
  have hbL := hNL x7 h7L
  have hbR := hNR x7 h7R
  have hx7ge1 : (1 : ℝ) ≤ (↑x7 : ℝ) := by
    have h1 : (1 : ℕ) ≤ x7 := le_trans (le_max_right (max x6L x6R) 1) h7
    exact_mod_cast h1
  have hd : x7 / 2 ≤ x7 := Nat.div_le_self x7 2
  have hwin : Finset.Icc x7 (2 * x7) =
      Finset.Icc x7 (x7 + x7 / 2) ∪ Finset.Icc (x7 + x7 / 2 + 1) (2 * x7) := by
    have h1 : x7 ≤ x7 + x7 / 2 + 1 := by omega
    have h2 : x7 + x7 / 2 ≤ 2 * x7 := by omega
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hlo, hhi⟩
      by_cases hc : n ≤ x7 + x7 / 2
      · exact Or.inl ⟨hlo, hc⟩
      · exact Or.inr ⟨by omega, hhi⟩
    · rintro (⟨hlo, hc⟩ | ⟨hc, hhi⟩)
      · exact ⟨hlo, le_trans hc h2⟩
      · exact ⟨le_trans h1 hc, hhi⟩
  rw [hwin, Finset.filter_union]
  change (↑((((Finset.Icc x7 (x7 + x7 / 2)).filter Q)) ∪ (((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q))).card : ℝ) ≤ (x5L + x5R) * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R)
  have hcard : (↑((((Finset.Icc x7 (x7 + x7 / 2)).filter Q)) ∪ (((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q))).card : ℝ) ≤
      (↑(((Finset.Icc x7 (x7 + x7 / 2)).filter Q)).card : ℝ) + (↑(((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q)).card : ℝ) := by
    have hun : (((Finset.Icc x7 (x7 + x7 / 2)).filter Q) ∪ ((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q)).card ≤ (((Finset.Icc x7 (x7 + x7 / 2)).filter Q)).card + (((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q)).card :=
      Finset.card_union_le ((Finset.Icc x7 (x7 + x7 / 2)).filter Q) ((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q)
    exact_mod_cast hun
  have bL : (↑(((Finset.Icc x7 (x7 + x7 / 2)).filter Q)).card : ℝ) ≤ x5L * (↑x7 : ℝ) ^ ((1 : ℝ) - x4L) := hbL
  have bR : (↑(((Finset.Icc (x7 + x7 / 2 + 1) (2 * x7)).filter Q)).card : ℝ) ≤ x5R * (↑x7 : ℝ) ^ ((1 : ℝ) - x4R) := hbR
  have eL : (↑x7 : ℝ) ^ ((1 : ℝ) - x4L) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) :=
    Real.rpow_le_rpow_of_exponent_le hx7ge1 (by linarith [min_le_left x4L x4R])
  have eR : (↑x7 : ℝ) ^ ((1 : ℝ) - x4R) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) :=
    Real.rpow_le_rpow_of_exponent_le hx7ge1 (by linarith [min_le_right x4L x4R])
  have mL : x5L * (↑x7 : ℝ) ^ ((1 : ℝ) - x4L) ≤
      x5L * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) :=
    mul_le_mul_of_nonneg_left eL (le_of_lt h5L0)
  have mR : x5R * (↑x7 : ℝ) ^ ((1 : ℝ) - x4R) ≤
      x5R * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) :=
    mul_le_mul_of_nonneg_left eR (le_of_lt h5R0)
  have hring : x5L * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) +
      x5R * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) =
      (x5L + x5R) * (↑x7 : ℝ) ^ ((1 : ℝ) - min x4L x4R) := by ring
  linarith [hcard, bL, bR, mL, mR, hring]
