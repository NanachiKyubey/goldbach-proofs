import Mathlib

-- Cut of `L-goldbach-cut-286cff235156ee4a7deeaa2c`.
--
-- The frozen task asks for a threshold N such that every 2 * n ^ 6 with n ≥ N is a sum of
-- two primes with p ≤ q.  Two independent inputs are isolated.
--
-- (1) `h₁` is the analytic input: positivity of the prime-pair count, i.e. the weighted
--     representation count supplied by the circle method (major-arc main term plus the
--     deep-minor saving).  This is the true obstruction of the frozen task.
--
-- (2) `h₂` is the combinatorial input: a positive count yields a witness pair together with
--     its ordering, p ≤ q.  It only reads one member of a finite set and rewrites a
--     natural-number equation, so it needs no analysis.
--
-- child 1 zh: 表示数正性（解析输入）：存在阈值，使每个 n ≥ N 的 2*n^6 在 1 到 2*n^6 之间至少有一个素数 p 且 2*n^6 − p 也为素数。
-- child 1 en: Positivity of the prime-pair count: for some N and every n ≥ N the count of p with p and 2*n^6 - p both prime is positive.
-- child 2 zh: 有限集抽取与排序：表示数为正时可取出一个素因子对，并交换到 p ≤ q。
-- child 2 en: Finite-set extraction and ordering: a positive count yields a pair of primes summing to 2*n^6, ordered so that p ≤ q.

theorem Conjectures.Cuts.Cutf8b7953b727e58d911b10c63
    (h₁ : ∃ (N : ℕ), ∀ n : ℕ, N ≤ n →
      (0 : ℕ) < {p ∈ Finset.range (2 * n ^ 6 + 1) |
        Nat.Prime p ∧ Nat.Prime (2 * n ^ 6 - p)}.card)
    (h₂ : ∀ n : ℕ,
      (0 : ℕ) < {p ∈ Finset.range (2 * n ^ 6 + 1) |
        Nat.Prime p ∧ Nat.Prime (2 * n ^ 6 - p)}.card →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n ^ 6 ∧ p ≤ q) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 →
      ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧
        x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≤ x5) := by
  obtain ⟨N, hN⟩ := h₁
  exact ⟨N, fun n hn => h₂ n (hN n hn)⟩
