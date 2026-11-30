import Mathlib

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 右半不等式 (原文对 x ≥ 46909074 成立) 在 x > 10^15 上的特例: 素数倒数和 (p ≤ x) 不超过 log log x + B 加上 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), right inequality (stated for x >= 46909074), specialised to x > 10^15: the sum of 1/p over p <= x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x).
-- child 2 zh: 剩余段 10^15 < x 且 log x ≤ 88 上, 同一显式上界 log log x + B + 6836e-9/log x 成立。
-- child 2 en: Residual range 10^15 < x with log x <= 88: the same explicit upper bound log log x + B + 6836e-9/log x holds.
-- Reason: Axler's error 1/(20 L^3) + 3/(16 L^4) is below 6836e-9/L once L = log x >= 88, so the
-- published bound (Theta error 0.15 x/log^3 x plus Abel summation) settles log x > 88; only
-- 10^15 < x <= e^88 still needs sharper zero-based Theta bounds. The sum over p < ceil(x) is at
-- most the sum over p <= floor(x).

theorem Conjectures.Cuts.Cuta848b96d4c77eeb74801151d
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log x2 ≤ (88 : ℝ) → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx
  by_cases hcut : Real.log x ≤ 88
  · exact h₂ x hx hcut
  push Not at hcut
  have hA := h₁ x hx
  have hsub : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.ceil_le_floor_add_one x)))
      (fun i _ _ => by positivity)
  have hL0 : 0 < Real.log x := by linarith
  have key : (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ))
      ≤ 6836e-9 / Real.log x := by
    set t := Real.log x with ht
    have e : (1 : ℝ) / ((20 : ℝ) * t ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * t ^ (4 : ℕ))
        = (4 * t + 15) / (80 * t ^ 4) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) hL0]
    have p2 : (88 : ℝ) * t ≤ t ^ 2 := by nlinarith
    have p3 : (88 : ℝ) * t ^ 2 ≤ t ^ 3 := by nlinarith
    have p4 : (88 : ℝ) * t ^ 3 ≤ t ^ 4 := by nlinarith
    norm_num
    nlinarith
  linarith
