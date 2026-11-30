import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 小情形闭合：存在自然数阈值 N，使每个 n 至少为 N 且至多为 1000 时，正常数 1/10 乘以 n 除以 log n 的平方不超过严格短窗 (n, 51n/50) 内孪生素数对的计数。
-- child 1 en: Small-range closure: some natural threshold N makes the constant 1/10 times n over the square of log n bounded by the twin-prime-pair count in the strict short window (n, 51n/50), for every n between N and 1000.
-- child 2 zh: 大情形闭合：存在自然数阈值 M，使每个超过 1000 的 n 满足 n 除以 log n 的平方不超过同一短窗内孪生素数对的计数。
-- child 2 en: Large-range closure: some natural threshold M makes n over the square of log n bounded by the same short-window twin-pair count, for every n above 1000.

theorem Conjectures.Cuts.Cut2acc41b84721b4f4028c77c3
    (h₁ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → n ≤ 1000 →
      (1 / 10 : ℝ) * ↑n / Real.log ↑n ^ (2 : ℕ) ≤
        ↑{x5 ∈ Finset.range ((2 : ℕ) * n + (1 : ℕ)) |
            n < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * n ∧
              Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∃ (M : ℕ), ∀ (n : ℕ), M ≤ n → 1000 < n →
      ↑n / Real.log ↑n ^ (2 : ℕ) ≤
        ↑{x5 ∈ Finset.range ((2 : ℕ) * n + (1 : ℕ)) |
            n < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * n ∧
              Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨N, hN⟩ := h₁
  obtain ⟨M, hM⟩ := h₂
  refine ⟨(1 / 10 : ℝ), by norm_num, max N M, ?_⟩
  intro n hn
  by_cases hsmall : n ≤ 1000
  · exact hN n (le_trans (le_max_left N M) hn) hsmall
  · have hbig : 1000 < n := Nat.lt_of_not_ge hsmall
    have hMle : M ≤ n := le_trans (le_max_right N M) hn
    have hweight_nonneg : 0 ≤ ↑n / Real.log ↑n ^ (2 : ℕ) := by positivity
    have hhalf_le : (1 / 10 : ℝ) * (↑n / Real.log ↑n ^ (2 : ℕ)) ≤
        ↑n / Real.log ↑n ^ (2 : ℕ) := by linarith
    have hhalf_mul : (1 / 10 : ℝ) * ↑n / Real.log ↑n ^ (2 : ℕ) =
        (1 / 10 : ℝ) * (↑n / Real.log ↑n ^ (2 : ℕ)) := by ring
    calc
      (1 / 10 : ℝ) * ↑n / Real.log ↑n ^ (2 : ℕ)
          = (1 / 10 : ℝ) * (↑n / Real.log ↑n ^ (2 : ℕ)) := hhalf_mul
      _ ≤ ↑n / Real.log ↑n ^ (2 : ℕ) := hhalf_le
      _ ≤ ↑{x5 ∈ Finset.range ((2 : ℕ) * n + (1 : ℕ)) |
            n < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * n ∧
              Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card := hM n hMle hbig
