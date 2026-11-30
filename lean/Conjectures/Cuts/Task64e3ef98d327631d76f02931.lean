import Mathlib

theorem Conjectures.Cuts.Task64e3ef98d327631d76f02931 :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → |∑ x4 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x2), ∑ x5 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x2 - x4) with x5 = x4, (ArithmeticFunction.vonMangoldt x4 - (1 : ℝ)) * (ArithmeticFunction.vonMangoldt x5 - (1 : ℝ))| ≤ x1 * ↑((2 : ℕ) ^ x2) * Real.log ↑((2 : ℕ) ^ x2) ^ (2 : ℕ)) := by
  classical
  refine ⟨16, by norm_num, fun k hk => ?_⟩
  set N : ℕ := 2 ^ k
  have hN2_nat : 2 ≤ N := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2_nat
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogN : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hterm : ∀ a ∈ Finset.Icc 1 N,
      |(ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt a - 1)| ≤
        9 * (Real.log (N : ℝ)) ^ 2 := by
    intro a ha
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have ha_le_N : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    have hv_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
    have hv_le : ArithmeticFunction.vonMangoldt a ≤ Real.log (N : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ha_pos ha_le_N)
    have habs : |ArithmeticFunction.vonMangoldt a - 1| ≤ 3 * Real.log (N : ℝ) := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc
      |(ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt a - 1)|
        = |ArithmeticFunction.vonMangoldt a - 1| ^ 2 := by rw [abs_mul, sq]
      _ ≤ (3 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      |∑ b ∈ Finset.Icc 1 (N - a) with b = a,
          (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        9 * (Real.log (N : ℝ)) ^ 2 := by
    intro a ha
    set Sa := {b ∈ Finset.Icc 1 (N - a) | b = a}
    have hsub : Sa ⊆ ({a} : Finset ℕ) := by
      intro b hb
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hb).2
    have hcard : (Sa.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc
      |∑ b ∈ Sa, (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)|
        ≤ ∑ b ∈ Sa, |(ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Sa, 9 * (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [(Finset.mem_filter.mp hb).2]
        exact hterm a ha
      _ = (Sa.card : ℝ) * (9 * (Real.log (N : ℝ)) ^ 2) := by simp
      _ ≤ 1 * (9 * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  calc
    |∑ a ∈ Finset.Icc 1 N,
        ∑ b ∈ Finset.Icc 1 (N - a) with b = a,
          (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)|
      ≤ ∑ a ∈ Finset.Icc 1 N,
          |∑ b ∈ Finset.Icc 1 (N - a) with b = a,
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 N, 9 * (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hinner
    _ = (N : ℝ) * (9 * (Real.log (N : ℝ)) ^ 2) := by simp
    _ ≤ 16 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.log (N : ℝ))]
