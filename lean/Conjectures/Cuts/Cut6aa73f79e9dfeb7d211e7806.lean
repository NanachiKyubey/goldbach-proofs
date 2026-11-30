import Mathlib

-- child 1 zh: 在每个充分大的二幂目标的中央窗内，双冯·曼戈尔特权相关至少为目标的固定正比例。
-- child 1 en: The central von Mangoldt correlation is at least a fixed positive multiple of each sufficiently large power-of-two target.
-- child 2 zh: 计数目标中两端高次素数幂所需的预算，最终小于目标除以对数平方的任意正倍数。
-- child 2 en: The two-endpoint budget for proper prime powers is eventually bounded by any positive multiple of the target divided by its squared logarithm.

open Finset in
theorem Conjectures.Cuts.Cut6aa73f79e9dfeb7d211e7806
    (hMass : ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ k ≥ K,
      let N : ℕ := 2 ^ k
      let W := (range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      a * (N : ℝ) ≤ ∑ p ∈ W,
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (N - p))
    (hBudget : ∀ b : ℝ, 0 < b → ∃ K : ℕ, ∀ k ≥ K,
      let N : ℕ := 2 ^ k
      ((2 * ((N.sqrt + 1) * (Nat.log 2 N + 1)) : ℕ) : ℝ) ≤
        b * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         have x7 : Finset ℕ := {x7 ∈ x6 | IsPrimePow x7 ∧ IsPrimePow (x5 - x7)};         x1 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) + ↑((2 : ℕ) * ((x5.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x5 + (1 : ℕ)))) ≤ ↑x7.card) := by
  classical
  obtain ⟨a, ha, K₁, h₁⟩ := hMass
  have haHalf : 0 < a / 2 := by positivity
  obtain ⟨K₂, h₂⟩ := hBudget (a / 2) haHalf
  refine ⟨a / 2, haHalf, max (max K₁ K₂) 1, ?_⟩
  intro k hk
  let N : ℕ := 2 ^ k
  let W := (range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
  let P := W.filter (fun p => IsPrimePow p ∧ IsPrimePow (N - p))
  let weight (p : ℕ) : ℝ :=
    ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (N - p)
  let L := Real.log (N : ℝ)
  let B : ℕ := 2 * ((N.sqrt + 1) * (Nat.log 2 N + 1))
  change a / 2 * (N : ℝ) / L ^ 2 + (B : ℝ) ≤ (P.card : ℝ)
  have hk₀ : k ≠ 0 := by
    have hk₁ : 1 ≤ k := (le_max_right _ _).trans hk
    omega
  have hN : (1 : ℝ) < N := by
    exact_mod_cast (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hk₀)
  have hL : 0 < L := Real.log_pos hN
  have hWeighted : a * (N : ℝ) ≤ ∑ p ∈ W, weight p :=
    h₁ k ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  have hReserve : (B : ℝ) ≤ a / 2 * (N : ℝ) / L ^ 2 :=
    h₂ k ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have hSupport : (∑ p ∈ P, weight p) = ∑ p ∈ W, weight p := by
    rw [show P = W.filter _ from rfl, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : IsPrimePow p ∧ IsPrimePow (N - p)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      rcases not_and_or.mp h with h | h
      · simp [weight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
      · simp [weight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  have hCap : (∑ p ∈ P, weight p) ≤ (P.card : ℝ) * L ^ 2 := by
    calc
      _ ≤ ∑ _p ∈ P, L ^ 2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpW, hpPower, hqPower⟩ := mem_filter.mp hp
        have hpN := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hpW).1)
        have hΛ (m : ℕ) (hm : IsPrimePow m) (hmN : m ≤ N) :
            ArithmeticFunction.vonMangoldt m ≤ L :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hm.pos) (by exact_mod_cast hmN))
        rw [pow_two]
        exact mul_le_mul (hΛ p hpPower hpN) (hΛ (N - p) hqPower (Nat.sub_le _ _))
          ArithmeticFunction.vonMangoldt_nonneg hL.le
      _ = _ := by simp
  have hCount : a * (N : ℝ) / L ^ 2 ≤ (P.card : ℝ) :=
    (div_le_iff₀ (sq_pos_of_pos hL)).mpr (hWeighted.trans (hSupport ▸ hCap))
  calc
    _ ≤ a / 2 * (N : ℝ) / L ^ 2 + a / 2 * (N : ℝ) / L ^ 2 := by
      exact add_le_add le_rfl hReserve
    _ = a * (N : ℝ) / L ^ 2 := by ring
    _ ≤ _ := hCount
