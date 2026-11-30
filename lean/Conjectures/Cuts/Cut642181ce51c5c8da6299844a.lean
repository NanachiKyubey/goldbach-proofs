import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 仅在相隔 1024 的网格点验证中心化切比雪夫偏差，并留出显式的段内误差余量。
-- child 1 en: Verify the centered Chebyshev discrepancy on a grid of spacing 1024 with an explicit reserve for interpolation.
-- child 2 zh: 对长度至多 1023 的区间，给出中心化切比雪夫偏差增量的统一对数上界。
-- child 2 en: Bound the increment of the centered Chebyshev discrepancy on intervals of length at most 1023 by an explicit logarithmic budget.
theorem Conjectures.Cuts.Cut642181ce51c5c8da6299844a
    (hgrid : let D := fun (q a t : ℕ) =>
    (∑ j ∈ (Finset.range (t+1)).filter (fun j => j % q = a % q), ArithmeticFunction.vonMangoldt j) -
      (∑ j ∈ Finset.range (t+1), ArithmeticFunction.vonMangoldt j) / (q.totient:ℝ)
  let B := fun (q t : ℕ) => (4:ℝ)*Real.sqrt t + Real.log t -
      (94/100:ℝ)*Real.sqrt t / (q.totient:ℝ)
  ∀ q a y : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
    8000000000 ≤ y → y ≤ 10^12 → 1024 ∣ y-8000000000 →
    |D q a y| + (1023:ℝ)*Real.log (10^12:ℝ) ≤ B q y)
    (hinc : let D := fun (q a t : ℕ) =>
    (∑ j ∈ (Finset.range (t+1)).filter (fun j => j % q = a % q), ArithmeticFunction.vonMangoldt j) -
      (∑ j ∈ Finset.range (t+1), ArithmeticFunction.vonMangoldt j) / (q.totient:ℝ)
  ∀ q a y x : ℕ, 3 ≤ q → y ≤ x → x-y ≤ 1023 → x ≤ 10^12 →
    |D q a x - D q a y| ≤ (1023:ℝ)*Real.log (10^12:ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x10) / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 - (94 / 100 : ℝ) * √↑x3 / ↑x1.totient) := by
  let D := fun (q a t : ℕ) =>
    (∑ j ∈ (Finset.range (t+1)).filter (fun j => j % q = a % q), ArithmeticFunction.vonMangoldt j) -
      (∑ j ∈ Finset.range (t+1), ArithmeticFunction.vonMangoldt j) / (q.totient:ℝ)
  let B := fun (q t : ℕ) => (4:ℝ)*Real.sqrt t + Real.log t -
      (94/100:ℝ)*Real.sqrt t / (q.totient:ℝ)
  change ∀ q a y : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q → 8000000000 ≤ y →
    y ≤ 10^12 → 1024 ∣ y-8000000000 → |D q a y| + (1023:ℝ)*Real.log (10^12:ℝ) ≤ B q y at hgrid
  change ∀ q a y x : ℕ, 3 ≤ q → y ≤ x → x-y ≤ 1023 → x ≤ 10^12 →
    |D q a x - D q a y| ≤ (1023:ℝ)*Real.log (10^12:ℝ) at hinc
  intro q a x hq hq' ha hc hx hx'
  change |D q a x| ≤ B q x
  let y := 8000000000 + (x - 8000000000) / 1024 * 1024
  have hy : 8000000000 ≤ y := by dsimp [y]; omega
  have hyx : y ≤ x := by dsimp [y]; omega
  have hwidth : x-y ≤ 1023 := by dsimp [y]; omega
  have hdvd : 1024 ∣ y - 8000000000 := by
    refine ⟨(x-8000000000)/1024, ?_⟩
    dsimp [y]; omega
  have hg := hgrid q a y hq hq' ha hc hy (hyx.trans hx') hdvd
  have hi := hinc q a y x hq hyx hwidth hx'
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hcoef : 0 ≤ (4:ℝ) - (94/100:ℝ)/(q.totient:ℝ) := by
    have hp : 0 < (q.totient:ℝ) := by linarith
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    linarith
  have hs := Real.sqrt_le_sqrt (show (y:ℝ) ≤ x by exact_mod_cast hyx)
  have hlog := Real.log_le_log (show (0:ℝ) < y by exact_mod_cast (show 0 < y by omega))
    (show (y:ℝ) ≤ x by exact_mod_cast hyx)
  have hb : B q y ≤ B q x := by
    dsimp [B]
    have hm := mul_le_mul_of_nonneg_left hs hcoef
    simp only [div_eq_mul_inv] at hm ⊢
    linarith only [hm,hlog]
  calc |D q a x| = |(D q a x - D q a y) + D q a y| := by rw [sub_add_cancel]
       _ ≤ |D q a x - D q a y| + |D q a y| := abs_add_le _ _
       _ ≤ B q x := by linarith only [hi,hg,hb]
