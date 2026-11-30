import Mathlib

-- child 1 zh: 对每个固定的 0<c<1，区块内的双陈例外计数满足 n^(1-c) 上界（起点常数与指数分离）。
-- child 1 en: For each fixed 0<c<1, the block count of two-Chen exceptions is at most n^(1-c) (threshold separated from the exponent).
-- child 2 zh: 存在指数 c 严格位于 (0,1) 中。
-- child 2 en: There exists an exponent c strictly between 0 and 1.

theorem Conjectures.Cuts.Cutc59261cb873b936f95103f9f
    (h₁ : ∀ (c : ℝ), 0 < c → c < 1 →
      let x1 : ℕ → Prop := fun (n : ℕ) => Nat.Prime n ∧ (n + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)
      let x2 : ℕ → Prop := fun (m : ℕ) => m % (6 : ℕ) = (4 : ℕ) ∧
        {k ∈ Finset.range (m + (1 : ℕ)) | x1 k ∧ x1 (m - k)}.card = (0 : ℕ)
      ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ), n ≤ m → m ≤ (8 : ℕ) * n →
        (↑(Finset.filter x2 (Finset.Ico (m * n) ((m + (1 : ℕ)) * n))).card : ℝ) ≤ (↑n : ℝ) ^ ((1 : ℝ) - c))
    (h₂ : ∃ (c : ℝ), (0 : ℝ) < c ∧ c < (1 : ℝ))
    : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  dsimp only
  obtain ⟨c, hc0, hc1⟩ := h₂
  exact ⟨c, hc0, hc1, h₁ c hc0 hc1⟩
