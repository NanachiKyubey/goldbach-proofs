import Mathlib

-- child 1 zh: 起点为零的窗口：对每个充分大的偶数 N 与 H ≥ N^(817/1000)，[0,H] 中使 N-p 至少为 2 且没有不超过 N^(1/10) 的素因子的素数 p 至少有 c·C₀·D·H/(log N)² 个；这是 Bombieri–Vinogradov 定理（水平约 H^(1/2)）配合线性下界筛的情形。
-- child 1 en: Windows starting at zero: for every large even N and H at least N^(817/1000), at least c*C0*D*H/(log N)^2 primes p in [0,H] have N-p at least 2 with no prime factor at most N^(1/10); this is the case handled by Bombieri-Vinogradov (level about H^(1/2)) plus the linear lower-bound sieve.
-- child 2 zh: 长移动窗口：当 H ≥ N^(697/800) 时，对每个满足 2A ≤ N 且 A+H ≤ N 的起点 A，同一筛下界成立；窗口不从零开始，需要短区间型 Bombieri–Vinogradov 定理。
-- child 2 en: Long moving windows: when H is at least N^(697/800), the same sieve lower bound holds for every start A with 2A at most N and A+H at most N; here the window does not start at zero, so a short-interval Bombieri-Vinogradov theorem is needed.

theorem Conjectures.Cuts.Cut9f3911c1f19c39c456f66396
    (hZero : (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)))
    (hLong : (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   (↑x4 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x6 : ℝ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ))) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) ∨ (↑x4 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x6 : ℝ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  have hC0 : (0 : ℝ) ≤ ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ) := by
    apply tprod_nonneg
    intro p
    split_ifs with hp
    · have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).2 hsq
      linarith
    · norm_num
  have hD : ∀ N : ℕ, (0 : ℝ) ≤ ∏ x14 ∈ N.primeFactors with (2 : ℕ) < x14,
      ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ)) := by
    intro N
    apply Finset.prod_nonneg
    intro p hp
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have mono : ∀ {a b K D H L : ℝ}, a ≤ b → 0 ≤ K → 0 ≤ D → 0 ≤ H →
      a * K * D * H / L ^ 2 ≤ b * K * D * H / L ^ 2 := by
    intro a b K D H L hab hK hD' hH
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hK) hD') hH
  dsimp only at hZero hLong ⊢
  obtain ⟨c0, hc0, N0, h0⟩ := hZero
  obtain ⟨c1, hc1, N1, h1⟩ := hLong
  refine ⟨min c0 c1, lt_min hc0 hc1, max N0 N1, ?_⟩
  intro N A H hN hEven h2A hAH hH hcase
  rcases hcase with hA | hL
  · exact (mono (min_le_left c0 c1) hC0 (hD N) (Nat.cast_nonneg H)).trans
      (h0 N A H ((le_max_left N0 N1).trans hN) hEven h2A hAH hH hA)
  · exact (mono (min_le_right c0 c1) hC0 (hD N) (Nat.cast_nonneg H)).trans
      (h1 N A H ((le_max_right N0 N1).trans hN) hEven h2A hAH hH hL)
