import Mathlib

/-!
Cut of `L-goldbach-cut-d449e57c05c626021de41f56` by the window scale H^3 <= X.

The polylogarithmic exception bound on short windows is split into the genuinely small
windows H^3 <= X and the large windows X < H^3 (with H^2 <= X), each stated with an
arbitrary positive polylog budget. This is the standard division of labour for such
estimates: the small range is handled by pointwise analysis of individual shifts, the
large range by a moment or sieve argument.

child 1 zh: 对任意正的幂次预算，小窗 H^3 ≤ X（且 H^2 ≤ X）上的无表示偶数个数满足对数余量幂节省。
child 1 en: For every positive polylog budget, the small windows H^3 <= X (with H^2 <= X) satisfy the polylogarithmic exception saving.

child 2 zh: 对任意正的幂次预算，大窗 X < H^3（且 H^2 ≤ X）上的无表示偶数个数满足对数余量幂节省。
child 2 en: For every positive polylog budget, the large windows X < H^3 (with H^2 <= X) satisfy the polylogarithmic exception saving.
-/

theorem Conjectures.Cuts.Cut038b91fe7ecc6e7fe6083eb4
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → x7 ^ (3 : ℕ) ≤ x6 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → x6 < x7 ^ (3 : ℕ) → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1 := by
  classical
  intro x1 hx1
  obtain ⟨N1, hN1⟩ := h₁ x1 hx1 1 1 one_pos one_pos
  obtain ⟨N2, hN2⟩ := h₂ x1 hx1 1 1 one_pos one_pos
  refine ⟨(1 : ℝ), (1 : ℝ), one_pos, one_pos, max N1 N2, ?_⟩
  intro x6 x7 hx56 hx76 hx76sq hlog
  by_cases hc : x7 ^ (3 : ℕ) ≤ x6
  · exact hN1 x6 x7 (le_trans (le_max_left _ _) hx56) hx76 hx76sq hlog hc
  · exact hN2 x6 x7 (le_trans (le_max_right _ _) hx56) hx76 hx76sq hlog (lt_of_not_ge hc)
