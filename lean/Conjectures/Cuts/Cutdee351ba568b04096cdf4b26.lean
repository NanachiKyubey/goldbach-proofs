import Mathlib

-- child 1 zh: 存在正的 x1，使每个 x2 都有更大的 x3：x1 乘（二倍区间内素数个数 × 区间内 n²+1<2x3 的 n 个数）不超过 x3 乘（配对计数和，每对记一）。
-- child 1 en: There is positive x1 such that every x2 admits a larger x3 with x1 times (prime count in Ioc x3 (2 x3) times the count of n in range (2 x3) with n squared plus one below 2 x3) bounded by x3 times the pair count (each pair counted once).
-- child 2 zh: x3 乘配对计数和被配对加权和（每对记对应素数本身）支配：每对的素数都大于 x3。
-- child 2 en: x3 times the pair count is dominated by the weighted pair sum (each pair weighted by its own prime), since every contributing prime exceeds x3.

theorem Conjectures.Cuts.Cutdee351ba568b04096cdf4b26
  (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ((↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card : ℝ) * (↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card : ℝ)) ≤ (x3 : ℝ) * ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (1 : ℝ) else (0 : ℝ))
  (h₂ : ∀ (x3 : ℕ), ((x3 : ℝ) * ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (1 : ℝ) else (0 : ℝ)) ≤ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (↑x4 : ℝ) else (0 : ℝ))
  : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ((↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card : ℝ) * (↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card : ℝ)) ≤ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (↑x4 : ℝ) else (0 : ℝ)) := by
  obtain ⟨x1, hx1, hmain⟩ := h₁
  refine ⟨x1, hx1, ?_⟩
  intro x2
  obtain ⟨x3, hx3, hle⟩ := hmain x2
  exact ⟨x3, hx3, le_trans hle (h₂ x3)⟩
