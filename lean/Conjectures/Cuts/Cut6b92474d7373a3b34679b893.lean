import Mathlib

open Finset

-- child 1 zh: 去掉与模数不互素的项，冯·芒戈尔特总权的损失至多为不同素因子数乘以 log X。
-- child 1 en: Removing integers sharing a factor with the modulus costs at most log X per distinct prime factor in the total von Mangoldt weight.
-- child 2 zh: 从十的十二次方起，模数上限对应的欧拉因子误差可显式吸收到三分之一的误差预算。
-- child 2 en: Above ten to the twelfth the elementary Euler-factor allowance is absorbed by one third of the target absolute error.
-- child 3 zh: 无模数的切比雪夫函数的显式误差，从固定阈值起控制在三分之一预算内。
-- child 3 en: Bound the explicit error in the unrestricted Chebyshev sum by one third of the target error from the fixed threshold onward.
-- child 4 zh: 每个互素剩余类的权与全体互素类平均权之差，统一控制在三分之一预算内。
-- child 4 en: Bound the discrepancy of each reduced residue class from the reduced-class mean by one third of the target error.

theorem Conjectures.Cuts.Cut6b92474d7373a3b34679b893
    (hEuler : ∀ q X : ℕ, 0 < q → 2 ≤ X → (∑ m ∈ Finset.range (X+1), ArithmeticFunction.vonMangoldt m) - (∑ m ∈ (Finset.range (X+1)).filter (fun m => Nat.Coprime m q), ArithmeticFunction.vonMangoldt m) ≤ (q.primeFactors.card : ℝ) * Real.log (X : ℝ))
    (hBudget : ∀ x : ℝ, (10 : ℝ)^12 ≤ x → (105 : ℝ) * Real.log x ≤ x / (10080 * Real.log x))
    (hPsi : ∀ X : ℕ, 10^12 ≤ X → |(∑ m ∈ Finset.range (X+1), ArithmeticFunction.vonMangoldt m) - (X : ℝ)| ≤ (X : ℝ) / (10080 * Real.log (X : ℝ)))
    (hClasses : ∀ q a X : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q → 10^12 ≤ X →
      |(∑ m ∈ (Finset.range (X+1)).filter (fun m => m % q = a % q), ArithmeticFunction.vonMangoldt m) - (∑ m ∈ (Finset.range (X+1)).filter (fun m => Nat.Coprime m q), ArithmeticFunction.vonMangoldt m) / (q.totient : ℝ)| ≤ (X : ℝ) / (10080 * Real.log (X : ℝ))) : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro q a X hq h105 ha hc hX
  let F := (∑ m ∈ Finset.range (X+1), ArithmeticFunction.vonMangoldt m)
  let R := (∑ m ∈ (Finset.range (X+1)).filter (fun m => Nat.Coprime m q), ArithmeticFunction.vonMangoldt m)
  let A := (∑ m ∈ (Finset.range (X+1)).filter (fun m => m % q = a % q), ArithmeticFunction.vonMangoldt m)
  let T := (q.totient : ℝ)
  let B := (X : ℝ) / (10080 * Real.log (X : ℝ))
  have hT : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr (by omega : 0 < q))
  have hT0 : 0 < T := by linarith
  have hrf : R ≤ F := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hcard : (q.primeFactors.card : ℝ) ≤ 105 := by
    have hi : q.primeFactors ⊆ Finset.Icc 1 q := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
    have hle := Finset.card_le_card hi
    simp at hle
    exact_mod_cast hle.trans h105
  have hpow : 2 ≤ X := by omega
  have he : F - R ≤ B := (hEuler q X (by omega) hpow).trans ((mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg X)).trans (hBudget X (by exact_mod_cast hX)))
  have hf : |F - (X : ℝ)| ≤ B := hPsi X hX
  have h0 : 0 ≤ B := (abs_nonneg _).trans hf
  have hcls : |A - R / T| ≤ B := hClasses q a X hq h105 ha hc hX
  have hmean : |R / T - (X : ℝ) / T| ≤ 2 * B := by
    rw [← sub_div,abs_div,abs_of_pos hT0]
    apply (div_le_iff₀ hT0).mpr
    have hdiff : |R-(X : ℝ)| ≤ 2*B := by
      rw [show R-(X : ℝ) = (F-(X : ℝ)) + (R-F) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonpos (sub_nonpos.mpr hrf)]; linarith)
    exact hdiff.trans (by nlinarith only [mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ 2*B)])
  change |A - (X : ℝ) / T| ≤ _
  calc
    _ = |(A - R/T) + (R/T - (X : ℝ)/T)| := by congr 1; ring
    _ ≤ |A - R/T| + |R/T - (X : ℝ)/T| := abs_add_le _ _
    _ ≤ 3*B := by linarith
    _ = _ := by dsimp [B]; ring
