import Mathlib

/-!
# 31 ≤ q ≤ 105 上显式 ψ 误差界的正负偏差二分

父题：对每个模数 q（31 ≤ q ≤ 105）、每个与 q 互素的剩余类 a、每个 x ≥ 10¹²，
冯·芒戈尔特函数在该剩余类上的和与 x/φ(q) 之差不超过 x/(3360·log x)。

本文件把父题按误差的**符号**拆成两个互不依赖的闭合命题：

* 正偏差：上述和减 x/φ(q) 不超过 x/(6720·log x)；
* 负偏差：其相反数也不超过 x/(6720·log x)。

组合方式即绝对值的基本刻画 `abs_le`：把两条单侧界合起来得到
x/(6720·log x) + x/(6720·log x) = x/(3360·log x)。
这样父题的常数 1/3360 正好是两份 1/6720 之和，两条子命题完全对称，
彼此可以独立攻克（各自只需一条单侧误差估计）。
-/

-- child 1 zh: 正偏差：31 ≤ q ≤ 105、a 与 q 互素、x ≥ 10¹² 时，该剩余类上的 ψ 误差不超过 x/(6720·log x)。
-- child 1 en: Positive deviation: for 31 ≤ q ≤ 105, a coprime to q and x ≥ 10¹², the psi error in that class is at most x over 6720 log x.
-- child 2 zh: 负偏差：同一假设下，该剩余类上的 ψ 误差的相反数也不超过 x/(6720·log x)。
-- child 2 en: Negative deviation: under the same hypotheses, the negative of that same psi error is at most x over 6720 log x.

theorem Conjectures.Cuts.Cut8103b80720469a75928d6d50
    (h₁ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h31 h105 hlt hcop h12
  have hp := h₁ x1 x2 x3 h31 h105 hlt hcop h12
  have hn := h₂ x1 x2 x3 h31 h105 hlt hcop h12
  have hx : (1 : ℝ) < ↑x3 := by
    have h : (1 : ℕ) < x3 := by
      calc (1 : ℕ) < (10 : ℕ) ^ (12 : ℕ) := by norm_num
        _ ≤ x3 := h12
    exact_mod_cast h
  have hlog : (0 : ℝ) < Real.log ↑x3 := Real.log_pos hx
  have hb : (0 : ℝ) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3) :=
    div_nonneg (Nat.cast_nonneg x3) (by nlinarith [hlog])
  have hp' : (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3) + ↑x3 / ((6720 : ℝ) * Real.log ↑x3) := by
    linarith
  have hn' : -(↑x3 / ((6720 : ℝ) * Real.log ↑x3) + ↑x3 / ((6720 : ℝ) * Real.log ↑x3)) ≤ (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) := by
    linarith
  have hglue : ↑x3 / ((6720 : ℝ) * Real.log ↑x3) + ↑x3 / ((6720 : ℝ) * Real.log ↑x3) = ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
    have hL : Real.log ↑x3 ≠ 0 := ne_of_gt hlog
    field_simp
    ring
  exact le_trans (abs_le.2 ⟨hn', hp'⟩) (le_of_eq hglue)