import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

namespace Goldbach.SieveRange2Buchstab

open Finset
open scoped Interval

/-- Evaluate the first `n` coefficients in ascending order of degree. -/
def polyEval {K : Type*} [Semiring K] (n : ℕ) (c : ℕ → K) (s : K) : K :=
  ∑ k ∈ range n, c k * s ^ k

/-- Coefficients of the product of the truncated polynomial by `a + b * s`. -/
def linearProduct {K : Type*} [Semiring K] (n : ℕ) (a b : K) (c : ℕ → K) (k : ℕ) : K :=
  (if k < n then a * c k else 0) + (if k = 0 then 0 else b * c (k - 1))

/-- Coefficients after integration, scaling by `m`, and adding a constant `A`. -/
def primitiveCoeff {K : Type*} [Field K] (A m : K) (c : ℕ → K) : ℕ → K
  | 0 => A
  | k + 1 => m * c k / (k + 1 : ℕ)

/-- Integral of the truncated polynomial from `a` to `b`. -/
def polyIntegral {K : Type*} [Field K] (n : ℕ) (c : ℕ → K) (a b : K) : K :=
  ∑ k ∈ range n, c k * ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1 : ℕ))

private lemma eval_linearProduct (n : ℕ) (a b : ℝ) (c : ℕ → ℝ) (s : ℝ) :
    polyEval (n + 1) (linearProduct n a b c) s = (a + b * s) * polyEval n c s := by
  have ha : (∑ k ∈ range (n + 1), (if k < n then a * c k else 0) * s ^ k) =
      a * polyEval n c s := by
    rw [sum_range_succ]
    simp only [lt_irrefl, if_false, zero_mul, add_zero, polyEval, mul_sum]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk), mul_assoc]
  have hb : (∑ k ∈ range (n + 1), (if k = 0 then 0 else b * c (k - 1)) * s ^ k) =
      (b * s) * polyEval n c s := by
    rw [sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_true, zero_mul, add_zero,
      polyEval, mul_sum]
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  simpa only [polyEval, linearProduct, add_mul, sum_add_distrib] using congrArg₂ (· + ·) ha hb

lemma polyEval_continuous (n : ℕ) (c : ℕ → ℝ) : Continuous (polyEval n c) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)

lemma integral_polyEval (n : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    (∫ x in a..b, polyEval n c x) = polyIntegral n c a b := by
  unfold polyEval polyIntegral
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, Nat.cast_add, Nat.cast_one]
  · exact fun k _ => (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _

lemma eval_primitiveCoeff (n : ℕ) (A m : ℝ) (c : ℕ → ℝ) (s : ℝ) :
    polyEval (n + 1) (primitiveCoeff A m c) s = A + m * (∫ y in (0 : ℝ)..s, polyEval n c y) := by
  rw [integral_polyEval]
  unfold polyEval polyIntegral
  rw [sum_range_succ']
  simp only [primitiveCoeff, pow_zero, mul_one, mul_sum, zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [add_comm A]
  exact congrArg (· + A) (sum_congr rfl fun k _ => by ring)

@[simp] lemma cast_polyEval (n : ℕ) (c : ℕ → ℚ) (s : ℚ) :
    ((polyEval n c s : ℚ) : ℝ) = polyEval n (fun k => (c k : ℝ)) (s : ℝ) := by
  simp [polyEval, Rat.cast_sum]

@[simp] lemma cast_polyIntegral (n : ℕ) (c : ℕ → ℚ) (a b : ℚ) :
    ((polyIntegral n c a b : ℚ) : ℝ) = polyIntegral n (fun k => (c k : ℝ)) (a : ℝ) (b : ℝ) := by
  simp [polyIntegral, Rat.cast_sum]

@[simp] lemma cast_linearProduct (n : ℕ) (a b : ℚ) (c : ℕ → ℚ) (k : ℕ) :
    ((linearProduct n a b c k : ℚ) : ℝ) = linearProduct n (a : ℝ) (b : ℝ) (fun j => (c j : ℝ)) k := by
  unfold linearProduct
  split_ifs <;> simp

@[simp] lemma cast_primitiveCoeff (A m : ℚ) (c : ℕ → ℚ) (k : ℕ) :
    ((primitiveCoeff A m c k : ℚ) : ℝ) = primitiveCoeff (A : ℝ) (m : ℝ) (fun j => (c j : ℝ)) k := by
  cases k <;> simp [primitiveCoeff]

/-- The sum of the absolute coefficient defects bounds the residual on the whole cell. -/
lemma rational_residual {n : ℕ} {a b ε : ℚ} {c d : ℕ → ℚ}
    (h : (∑ k ∈ range (n + 1), |linearProduct n a b c k - d k|) ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |((a : ℝ) + (b : ℝ) * s) * polyEval n (fun k => (c k : ℝ)) s -
      polyEval (n + 1) (fun k => (d k : ℝ)) s| ≤ (ε : ℝ) := by
  let r : ℕ → ℝ := fun k => (linearProduct n a b c k - d k : ℚ)
  have hr : ∑ k ∈ range (n + 1), |r k| ≤ (ε : ℝ) := by
    simpa only [r, Rat.cast_abs, Rat.cast_sum] using (show
      ((∑ k ∈ range (n + 1), |linearProduct n a b c k - d k| : ℚ) : ℝ) ≤ (ε : ℝ) by
        exact_mod_cast h)
  rw [← eval_linearProduct]
  simp only [polyEval, ← sum_sub_distrib, ← sub_mul, ← cast_linearProduct, ← Rat.cast_sub]
  calc
    |∑ k ∈ range (n + 1), r k * s ^ k| ≤ ∑ k ∈ range (n + 1), |r k * s ^ k| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n + 1), |r k| := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)
    _ ≤ _ := hr

end Goldbach.SieveRange2Buchstab
