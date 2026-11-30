import Mathlib

-- child 1 zh: 初段（x8 ≤ 10^12）：窗口例外计数满足冻结的上界，这一段可用有限范围核验处理。
-- child 1 en: Early range (x8 ≤ 10^12): the window exception count satisfies the frozen bound;
-- this segment is amenable to finite-range verification.
-- child 2 zh: 尾段（x8 ≥ 10^12）：同一上界在解析区间成立，主项由对数幂衰减控制。
-- child 2 en: Tail range (x8 ≥ 10^12): the same bound holds in the analytic regime, where the
-- logarithmic power saving controls the main term.

theorem Conjectures.Cuts.Cut0ab39f317d05e6b98d47dfc0
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 →
      ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (x8 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) → x9 ≤ x8 →
        (x8 : ℝ) ^ (7 / 120 : ℝ) * Real.log (x8 : ℝ) ^ x3 ≤ (x9 : ℝ) →
        ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧
          ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card
          ≤ x4 * (x9 : ℝ) / Real.log (x8 : ℝ) ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 →
      ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ (x8 : ℝ) → x9 ≤ x8 →
        (x8 : ℝ) ^ (7 / 120 : ℝ) * Real.log (x8 : ℝ) ^ x3 ≤ (x9 : ℝ) →
        ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧
          ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card
          ≤ x4 * (x9 : ℝ) / Real.log (x8 : ℝ) ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro x1 hx1 x3 x4 hx3 hx4
  obtain ⟨a, ha⟩ := h₁ x1 hx1 x3 x4 hx3 hx4
  obtain ⟨b, hb⟩ := h₂ x1 hx1 x3 x4 hx3 hx4
  refine ⟨max a b, ?_⟩
  intro x8 x9 hx8 hx9 hlog
  rcases le_total (x8 : ℝ) ((10 : ℝ) ^ (12 : ℕ)) with h | h
  · exact ha x8 x9 (le_trans (le_max_left a b) hx8) h hx9 hlog
  · exact hb x8 x9 (le_trans (le_max_right a b) hx8) h hx9 hlog
