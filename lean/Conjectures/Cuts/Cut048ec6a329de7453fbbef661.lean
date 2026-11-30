import Mathlib

/- L-goldbach-cut-f00bacf4037ddbe4a99d60e0, module Conjectures.Cuts.Cut048ec6a329de7453fbbef661.
   parent zh: 对 H 乘以 (1+log X)^(A+1) 仍小于整数平方根的较短窗口，证明中央素数表示不足的目标数界。
   parent en: Bound low central representation counts only in the remaining shorter windows where H times (1+log X)^(A+1) is less than the integer square root.
   h₁ zh: 方差核心：短窗 X^(7/120+ε) ≤ H ≤ X 内偶数 n 的中心素数表示计数（带 [n/3, 2n/3] 带约束）对均匀主项 μ = X/(1+log X)² 的二阶矩最终不超过 C·H·X²/(1+log X)^{A+4}。
   h₁ en: Variance core: on short windows X^(7/120+eps) <= H <= X the second moment of the central prime representation count (with the [n/3, 2n/3] band constraint) of even n around the uniform main term mu = X/(1+log X)^2 is eventually at most C·H·X²/(1+log X)^{A+4}.
   h₂ zh: 低值记账：有限集上非负函数取值低于 μ/2 的点集基数乘 (μ/2)² 不超过其关于 μ 的二阶矩。
   h₂ en: Low-value bookkeeping: on a finite set, the cardinality of the points where a nonnegative function is below mu/2, times (mu/2)^2, is at most its second moment around mu.
   h₃ zh: 增长比较：充分大的 X 满足 2(1+log X)² ≤ X^{1/4}。
   h₃ en: Growth comparison: for all sufficiently large X, 2(1+log X)^2 <= X^(1/4).
   目标集里的 n 满足中心表示计数 < 8^{log₁₆ n} ≤ n^{3/4} ≤ X^{3/4} ≤ μ/2（child 3 的增长比较，
   配合 16^{log₁₆ n} ≤ n 给出 8^{log₁₆ n} ≤ n^{3/4}）。于是 child 2 给出目标集基数乘 (μ/2)² 不超过
   二阶矩；再由 child 1 二阶矩 ≤ C·H·X²/(log)^{x4+4}，而 (μ/2)² = X²/(4(log)^4)，两者相除恰为
   4C·H/(log)^{x4+2} ≤ 4C·H/(log)^{x4}，常数取 4C。
-/
theorem Conjectures.Cuts.Cut048ec6a329de7453fbbef661
    (h₁ : ∀ (A : ℕ) (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ (X H : ℕ), T ≤ X → H ≤ X → (↑X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (↑H : ℝ) → (∑ n ∈ (Finset.Icc (X - H) X).filter (fun n => Even n), ((↑({x2 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (n - x2) ∧ n ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * n}.card) : ℝ) - (↑X : ℝ) / ((1 : ℝ) + Real.log (↑X : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ)) ≤ C * (↑H : ℝ) * (↑X : ℝ) ^ (2 : ℕ) / ((1 : ℝ) + Real.log (↑X : ℝ)) ^ (A + 4))
    (h₂ : ∀ (s z : Finset ℕ) (f : ℕ → ℝ) (μ : ℝ), (0 : ℝ) < μ → (∀ i ∈ z, i ∈ s ∧ f i < μ / 2) → (∀ i ∈ s, (0 : ℝ) ≤ f i) → (↑z.card : ℝ) * (μ / 2) ^ (2 : ℕ) ≤ ∑ i ∈ s, (f i - μ) ^ (2 : ℕ))
    (h₃ : ∃ (N₀ : ℕ), ∀ (X : ℕ), N₀ ≤ X → (2 : ℝ) * ((1 : ℝ) + Real.log (↑X : ℝ)) ^ (2 : ℕ) ≤ (↑X : ℝ) ^ ((1 : ℝ) / 4))
    :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2) ∧ x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}.card; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + (1 : ℕ)) < (↑x7.sqrt : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ x1 x13 < (8 : ℕ) ^ Nat.log (16 : ℕ) x13}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  refine fun x2 hx2 x4 => ?_
  obtain ⟨C, hC, T, hT⟩ := h₁ x4 x2 hx2
  obtain ⟨N₀, hN₀⟩ := h₃
  refine ⟨4 * C, by linarith [hC], max T N₀, fun x7 x8 hx7 hx8 hx8low hx8thin => ?_⟩
  have hx7ge1 : 1 ≤ x7 := by
    by_cases h0 : x7 = 0
    · subst h0
      simp at hx8thin
      linarith [hx8thin, (show (0 : ℝ) ≤ (↑x8 : ℝ) from Nat.cast_nonneg x8)]
    · omega
  have hx7r : (1 : ℝ) ≤ (↑x7 : ℝ) := by exact_mod_cast hx7ge1
  have hXp : (0 : ℝ) < (↑x7 : ℝ) := lt_of_lt_of_le zero_lt_one hx7r
  have hLpos : (0 : ℝ) < (1 : ℝ) + Real.log (↑x7 : ℝ) := by
    have h0 := Real.log_nonneg hx7r
    linarith
  have hμpos : (0 : ℝ) < (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2 :=
    div_pos hXp (by positivity)
  set μ : ℝ := (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2 with hμdef
  have hμ2pos : (0 : ℝ) < (μ / 2) ^ 2 := by positivity
  set z : Finset ℕ := {x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧
    {x2 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x13 - x2) ∧ x13 ≤ (3 : ℕ) * x2 ∧
      (3 : ℕ) * x2 ≤ (2 : ℕ) * x13}.card < (8 : ℕ) ^ Nat.log (16 : ℕ) x13} with hzdef
  set s : Finset ℕ := (Finset.Icc (x7 - x8) x7).filter (fun n => Even n) with hsdef
  set f : ℕ → ℝ := fun n => ({x2 ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (n - x2) ∧
    n ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * n}.card : ℝ) with hfdef
  have hzsub : ∀ i ∈ z, i ∈ s ∧ f i < μ / 2 := by
    intro i hi
    rw [hzdef] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨hin, heven, hlow⟩ := hi
    refine ⟨?_, ?_⟩
    · rw [hsdef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hin, heven⟩
    · simp only [hfdef]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have hc0 : (({x2 ∈ Finset.range (0 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (0 - x2) ∧
            (0 : ℕ) ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * 0}).card : ℝ) = 0 := by
          have hsub : (({x2 ∈ Finset.range (0 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (0 - x2) ∧
              (0 : ℕ) ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * 0} : Finset ℕ).card) = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x2 hx2
            simp only [Finset.mem_filter, Finset.mem_range] at hx2
            have h0 : x2 = 0 := by omega
            subst h0
            exact absurd hx2.2.1 (by decide)
          exact_mod_cast hsub
        rw [hc0]
        linarith [hμpos]
      · have h1 : (↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ) ≤ (↑i : ℝ) ^ ((3 : ℝ) / 4) := by
          have hp : (16 : ℕ) ^ Nat.log (16 : ℕ) i ≤ i := Nat.pow_log_le_self 16 (by omega)
          have hq : ((8 : ℕ) ^ Nat.log (16 : ℕ) i) ^ 4 ≤ (i : ℕ) ^ 3 := by
            have h4096 : (8 : ℕ) ^ 4 = (16 : ℕ) ^ 3 := by norm_num
            have e1 : ((8 : ℕ) ^ Nat.log (16 : ℕ) i) ^ 4
                = (16 : ℕ) ^ (Nat.log (16 : ℕ) i * 3) := by
              calc ((8 : ℕ) ^ Nat.log (16 : ℕ) i) ^ 4
                  = (8 : ℕ) ^ (Nat.log (16 : ℕ) i * 4) := (pow_mul 8 _ 4).symm
                _ = (8 : ℕ) ^ (4 * Nat.log (16 : ℕ) i) := by rw [mul_comm]
                _ = ((8 : ℕ) ^ 4) ^ Nat.log (16 : ℕ) i := (pow_mul 8 4 _)
                _ = ((16 : ℕ) ^ 3) ^ Nat.log (16 : ℕ) i := by rw [h4096]
                _ = (16 : ℕ) ^ (3 * Nat.log (16 : ℕ) i) := (pow_mul 16 3 _).symm
                _ = (16 : ℕ) ^ (Nat.log (16 : ℕ) i * 3) := by rw [mul_comm]
            rw [e1, pow_mul]
            exact Nat.pow_le_pow_left hp 3
          have c1 : ((↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ) ^ (4 : ℝ)) ≤ ((↑i : ℝ) ^ (3 : ℝ)) := by
            exact_mod_cast hq
          have r1 : (↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ)
              = ((↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
          calc (↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ)
              = ((↑((8 : ℕ) ^ Nat.log (16 : ℕ) i) : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := r1
            _ ≤ ((↑i : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) c1 (by positivity)
            _ = (↑i : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]
              norm_num
        have h2 : (↑i : ℝ) ^ ((3 : ℝ) / 4) ≤ (↑x7 : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hin.2) (by positivity)
        have h3 : (↑x7 : ℝ) ^ ((3 : ℝ) / 4) ≤ μ / 2 := by
          have hq := hN₀ x7 ((le_max_right T N₀).trans hx7)
          have hq' : (2 : ℝ) * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2 ≤ (↑x7 : ℝ) ^ ((1 : ℝ) / 4) := by
            rcases hq with h | h
            · exact le_of_lt h
            · exact le_of_eq h
          have hμ2' : μ / 2 = (↑x7 : ℝ) / (2 * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2) := by
            rw [hμdef]
            field_simp
          rw [hμ2', le_div_iff₀ (by positivity)]
          have h4 : (↑x7 : ℝ) ^ ((3 : ℝ) / 4) * (↑x7 : ℝ) ^ ((1 : ℝ) / 4) = (↑x7 : ℝ) := by
            rw [← Real.rpow_add hXp]
            congr 1
            norm_num
          calc (↑x7 : ℝ) ^ ((3 : ℝ) / 4) * (2 * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2)
              ≤ (↑x7 : ℝ) ^ ((3 : ℝ) / 4) * (↑x7 : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hq' (by positivity)
            _ = (↑x7 : ℝ) := h4
        exact lt_of_lt_of_le (by exact_mod_cast hlow) (le_trans h1 (le_trans h2 h3))
  have hA := h₂ s z f μ hμpos hzsub (fun n _ => Nat.cast_nonneg _)
  have hB := hT x7 x8 ((le_max_left T N₀).trans hx7) hx8 hx8low
  refine le_of_mul_le_mul_right ?_ hμ2pos
  calc (↑z.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ n ∈ s, (f n - μ) ^ 2 := hA
    _ ≤ C * (↑x8 : ℝ) * (↑x7 : ℝ) ^ 2 / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + 4) := hB
    _ = 4 * C * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 * (μ / 2) ^ 2 := by
        rw [pow_add, hμdef]
        field_simp [hXp, hLpos]
        norm_num
