import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

-- child 1 en: For every fixed logarithmic collar below the square root, all but O(H/log^A X) even targets in every such window have at least 8^floor(log_16 n) central prime representations.
-- child 1 zh: 在平方根以下任意固定对数宽度的窗口内，中央素数表示少于 8^floor(log_16 n) 的偶数至多为 O(H/log^A X) 个。
-- child 2 en: Bound low central representation counts only in the remaining shorter windows where H times (1+log X)^(A+1) is less than the integer square root.
-- child 2 zh: 对 H 乘以 (1+log X)^(A+1) 仍小于整数平方根的较短窗口，证明中央素数表示不足的目标数界。

theorem Conjectures.Cuts.Cut1f84ba7c942555fbd3abc1f0
  (hl : let K := fun n : ℕ => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p) ∧ n≤3*p ∧ 3*p≤2*n)).card; ∀ A B : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X.sqrt:ℝ) ≤ (H:ℝ)*(1+Real.log X)^B → ((((Finset.Icc (X-H) X).filter (fun n => Even n ∧ K n < 8^Nat.log 16 n)).card):ℝ) ≤ C*(H:ℝ)/(1+Real.log X)^A)
  (hs : let K := fun n : ℕ => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p) ∧ n≤3*p ∧ 3*p≤2*n)).card; ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ H → (H:ℝ)*(1+Real.log X)^(A+1) < (X.sqrt:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => Even n ∧ K n < 8^Nat.log 16 n)).card):ℝ) ≤ C*(H:ℝ)/(1+Real.log X)^A) : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2) ∧ x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ (x1 x12).card < (8 : ℕ) ^ Nat.log (16 : ℕ) x12}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro K ε hε A
  obtain ⟨C,hC,T,hT⟩ := hl A (A+1)
  obtain ⟨D,hD,U,hU⟩ := hs ε hε A
  refine ⟨max C D,hC.trans_le (le_max_left ..),max T U,?_⟩
  intro X H hX hHX hscale
  by_cases hcol : (X.sqrt:ℝ) ≤ (H:ℝ)*(1+Real.log X)^(A+1)
  · apply (hT X H ((le_max_left ..).trans hX) hHX hcol).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity)
  · apply (hU X H ((le_max_right ..).trans hX) hHX hscale (lt_of_not_ge hcol)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)
