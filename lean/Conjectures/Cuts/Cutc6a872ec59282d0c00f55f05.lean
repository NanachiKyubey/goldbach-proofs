import Mathlib

-- child 1 zh: 小范围截断 1 < n 且 n ≤ 100 上，n 与 n+1 的平方自由核之积的平方以某个正常数控制 n+1。
-- child 1 en: On the finite range 1 < n and n ≤ 100, the square of the product of the squarefree kernels of n and n+1 controls n+1 up to a positive constant.
-- child 2 zh: 大范围 n > 100 上，存在正常数与阈值，使得同一平方自由核估计最终成立。
-- child 2 en: On the range n > 100, there are a positive constant and a threshold beyond which the same squarefree-kernel estimate holds.

theorem Conjectures.Cuts.Cutc6a872ec59282d0c00f55f05
    (h₁ : ∃ c₁ : ℝ, (0 : ℝ) < c₁ ∧ ∀ n : ℕ, (1 : ℕ) < n → n ≤ (100 : ℕ) →
      (Nat.primeFactors (1 : ℕ)).prod id * n.primeFactors.prod id * ((1 : ℕ) + n).primeFactors.prod id < (1 : ℕ) + n →
      ↑((1 : ℕ) + n) ≤ c₁ * (↑((Nat.primeFactors (1 : ℕ)).prod id * n.primeFactors.prod id * ((1 : ℕ) + n).primeFactors.prod id) ^ (2 : ℕ)))
    (h₂ : ∃ c₂ : ℝ, (0 : ℝ) < c₂ ∧ ∃ N : ℕ, ∀ n : ℕ, (100 : ℕ) < n → N ≤ (1 : ℕ) + n →
      (Nat.primeFactors (1 : ℕ)).prod id * n.primeFactors.prod id * ((1 : ℕ) + n).primeFactors.prod id < (1 : ℕ) + n →
      ↑((1 : ℕ) + n) ≤ c₂ * (↑((Nat.primeFactors (1 : ℕ)).prod id * n.primeFactors.prod id * ((1 : ℕ) + n).primeFactors.prod id) ^ (2 : ℕ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), (1 : ℕ) < x3 → x2 ≤ (1 : ℕ) + x3 → (Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id < (1 : ℕ) + x3 → (1 : ℝ) + ↑x3 ≤ x1 * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ)) := by
  obtain ⟨c₁, hc₁, hsmall⟩ := h₁
  obtain ⟨c₂, hc₂, N, hlarge⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max (1 : ℕ) N, ?_⟩
  intro x3 hx3 hx2 hrad
  have hsq : (0 : ℝ) ≤ ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ) := by
    positivity
  by_cases hn : x3 ≤ (100 : ℕ)
  · have hs := hsmall x3 hx3 hn hrad
    have hcc : c₁ * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ) ≤ (c₁ + c₂) * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hsq
    have hcast : ((1 : ℝ) + ↑x3) = ↑((1 : ℕ) + x3) := by norm_num
    rw [hcast]
    exact le_trans hs hcc
  · have hbig : (100 : ℕ) < x3 := lt_of_not_ge hn
    have hN : N ≤ (1 : ℕ) + x3 := le_trans (le_max_right (1 : ℕ) N) hx2
    have hl := hlarge x3 hbig hN hrad
    have hcc : c₂ * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ) ≤ (c₁ + c₂) * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hsq
    have hcast : ((1 : ℝ) + ↑x3) = ↑((1 : ℕ) + x3) := by norm_num
    rw [hcast]
    exact le_trans hl hcc
