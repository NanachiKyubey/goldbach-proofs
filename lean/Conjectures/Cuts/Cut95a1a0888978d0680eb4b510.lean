import Mathlib

-- 把核心区间 0 < eps <= 3/8 的冻结例外界再按 N 的规模切成初始段与尾部：
-- child 1 zh: 初始段 2 <= N <= 10^12（可用基数 <= N 与 N <= 10^12 直接估计，见该子题）。
-- child 1 en: The initial segment 2 <= N <= 10^12 (card <= N and N <= 10^12 give the frozen bound).
-- child 2 zh: 尾部 N > 10^12（真正剩余的解析困难）。
-- child 2 en: The tail N > 10^12 (the remaining analytic difficulty).

set_option maxHeartbeats 400000 in
theorem Conjectures.Cuts.Cut95a1a0888978d0680eb4b510
    (h1 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → x8 ≤ (10 : ℕ) ^ (12 : ℕ) →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    (h2 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4))) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  intro P hdeg hlead eps heps heps38
  obtain ⟨C1, hC1, hb1⟩ := h1 P hdeg hlead eps heps heps38
  obtain ⟨C2, hC2, hb2⟩ := h2 P hdeg hlead eps heps heps38
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), ?_⟩
  intro N hN
  by_cases hsmall : N ≤ (10 : ℕ) ^ (12 : ℕ)
  · refine le_trans (hb1 N hN hsmall) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity)
  · refine le_trans (hb2 N (not_le.mp hsmall)) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity)
