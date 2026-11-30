import Mathlib

-- child 1 zh: Grimmelt（Goldbach numbers in short intervals，Ann. Sc. Norm. Super. Pisa Cl. Sci. (5)，2022，1395-1416 页，定理 1.1）原文：对任意 ε, A > 0，当 H ≤ X 且 H > X^(7/120+ε) 时，[X−H, X] 中不是两素数之和的偶数个数至多 C·H/(log X)^A（C、阈值依赖 ε, A）。
-- child 1 en: Grimmelt (Goldbach numbers in short intervals, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5), 2022, pp. 1395-1416, doi 10.2422/2036-2145.202002_001, Theorem 1.1) as stated: for every eps, A > 0, if H <= X and H > X^(7/120+eps), the even numbers in [X-H, X] that are not a sum of two primes number at most C H/(log X)^A, with C and the threshold depending on eps and A.
-- child 2 zh: 剩余的端点带：对任意 ε, A, B > 0，存在 δ > 0，使得充分大且不小于 10^12 的 x 与 x^(7/120)(log x)^A ≤ H ≤ x^(7/120+δ) 时，[x−H, x] 中不小于 4 的非哥德巴赫偶数至多 B·H/(log x)^ε。去掉 Grimmelt 定理里 ε 的全部新内容都在这里。
-- child 2 en: The remaining endpoint band: for every eps, A, B > 0 there is delta > 0 such that, for all large x >= 10^12 and x^(7/120) (log x)^A <= H <= x^(7/120+delta), the non-Goldbach even numbers n >= 4 in [x-H, x] number at most B H/(log x)^eps. All new content of removing the eps from Grimmelt's theorem sits here.

theorem Conjectures.Cuts.Cut5201f2dbb06aa3327f97534e
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x6 : ℝ) → (↑{x9 ∈ Finset.Icc (x5 - x6) x5 | Even x9 ∧ ∀ x10 ∈ Finset.range (x9 + (1 : ℕ)), ¬(Nat.Prime x10 ∧ Nat.Prime (x9 - x10))}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / Real.log (↑x5 : ℝ) ^ x2)
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → (10 : ℝ) ^ (12 : ℕ) ≤ (↑x9 : ℝ) → x10 ≤ x9 → (↑x9 : ℝ) ^ (7 / 120 : ℝ) * Real.log (↑x9 : ℝ) ^ x3 ≤ (↑x10 : ℝ) → (↑x10 : ℝ) ≤ (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x7) → (↑{x15 ∈ Finset.Icc (x9 - x10) x9 | (4 : ℕ) ≤ x15 ∧ Even x15 ∧ ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}.card : ℝ) ≤ x4 * (↑x10 : ℝ) / Real.log (↑x9 : ℝ) ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x14 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro e he A B hA hB
  obtain ⟨d, hd, N2, hN2⟩ := h2 e he A B hA hB
  obtain ⟨C, hC, X0, hX0⟩ := h1 d hd (e + 1) (by linarith)
  refine ⟨max N2 (max X0 ⌈Real.exp (C / B)⌉₊), ?_⟩
  intro X H hN h12 hHX hlow
  have hN2' : N2 ≤ X := le_trans (le_max_left _ _) hN
  have hX0' : X0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hE' : ⌈Real.exp (C / B)⌉₊ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  by_cases hb : (H : ℝ) ≤ (X : ℝ) ^ ((7 / 120 : ℝ) + d)
  · exact hN2 X H hN2' h12 hHX hlow hb
  · push Not at hb
    have hG := hX0 X H hX0' hHX hb
    have hsub : ({n ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))}.card : ℝ) ≤
        ({n ∈ Finset.Icc (X - H) X | Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))}.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun n hn => by
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.2.1, hn.2.2.2⟩)
    have hX1 : (1 : ℝ) < (X : ℝ) := by
      have : (1 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
      linarith
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hL : 0 < Real.log (X : ℝ) := Real.log_pos hX1
    have hCB : C / B ≤ Real.log (X : ℝ) := by
      rw [Real.le_log_iff_exp_le hXpos]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hE')
    have hCBL : C ≤ B * Real.log (X : ℝ) := by
      rw [div_le_iff₀ hB] at hCB
      linarith
    have hpow : Real.log (X : ℝ) ^ (e + 1) = Real.log (X : ℝ) ^ e * Real.log (X : ℝ) :=
      Real.rpow_add_one (ne_of_gt hL) e
    have hLe : 0 < Real.log (X : ℝ) ^ e := Real.rpow_pos_of_pos hL e
    have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hfin : C * (H : ℝ) / Real.log (X : ℝ) ^ (e + 1) ≤ B * (H : ℝ) / Real.log (X : ℝ) ^ e := by
      rw [hpow, div_le_div_iff₀ (mul_pos hLe hL) hLe]
      have : C * (H : ℝ) ≤ B * Real.log (X : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hCBL hH0
      nlinarith
    linarith
