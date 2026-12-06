import Goldbach.DoubleSieve5ChambersAuxAffine
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Taylor tail for the product of the coordinate reciprocals. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

def homogeneous {k : ℕ} (q : Fin k → ℝ) (r : ℕ) : ℝ :=
  ∑ e ∈ Nat.antidiagonalTuple k r, ∏ i, q i ^ e i

private def addExponent {k : ℕ} (e : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  fun j => e j + if j = i then 1 else 0

private theorem addExponent_sum {k : ℕ} (e : Fin k → ℕ) (i : Fin k) :
    (∑ j, addExponent e i j) = (∑ j, e j) + 1 := by
  simp [addExponent, sum_add_distrib]

private theorem addExponent_prod {k : ℕ} (q : Fin k → ℝ) (e : Fin k → ℕ) (i : Fin k) :
    (∏ j, q j ^ addExponent e i j) = q i * ∏ j, q j ^ e j := by
  simp only [addExponent, pow_add, prod_mul_distrib]
  rw [show (∏ j : Fin k, q j ^ (if j = i then 1 else 0)) = q i by
    rw [← mul_prod_erase _ (fun j : Fin k => q j ^ (if j = i then 1 else 0)) (mem_univ i)]
    rw [if_pos rfl, pow_one, prod_eq_one, mul_one]
    intro j hj
    rw [if_neg (mem_erase.mp hj).1, pow_zero]]
  ring

private theorem homogeneous_weight {k : ℕ} (q : Fin k → ℝ) (r : ℕ) (i : Fin k) :
    (∑ e ∈ Nat.antidiagonalTuple k (r + 1), (e i : ℝ) * ∏ j, q j ^ e j) =
      ∑ e ∈ Nat.antidiagonalTuple k r, ((e i : ℝ) + 1) * q i * ∏ j, q j ^ e j := by
  have he : (∑ e ∈ Nat.antidiagonalTuple k (r + 1), (e i : ℝ) * ∏ j, q j ^ e j) =
      ∑ e ∈ (Nat.antidiagonalTuple k (r + 1)).filter (fun e => 0 < e i), (e i : ℝ) * ∏ j, q j ^ e j := by
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : 0 < e i
    · simp [h]
    · have h₀ : e i = 0 := by omega
      simp [h₀]
  rw [he, eq_comm]
  apply sum_bij (fun e _ => addExponent e i)
  · intro e he
    simp only [mem_filter, Nat.mem_antidiagonalTuple, addExponent_sum] at he ⊢
    simp [he, addExponent]
  · intro e _ f _ he
    funext j
    have hj := congrFun he j
    exact Nat.add_right_cancel hj
  · intro e he
    rcases mem_filter.mp he with ⟨he, hi⟩
    let f : Fin k → ℕ := fun j => e j - if j = i then 1 else 0
    have hf : addExponent f i = e := by
      funext j
      by_cases hj : j = i
      · subst j; simp [addExponent, f, Nat.sub_add_cancel (show 1 ≤ e i by omega)]
      · simp [addExponent, f, hj]
    refine ⟨f, Nat.mem_antidiagonalTuple.mpr ?_, hf⟩
    have hs := Nat.mem_antidiagonalTuple.mp he
    rw [← hf, addExponent_sum] at hs
    omega
  · intro e _
    rw [addExponent_prod]
    simp [addExponent]
    ring

/-- The exact combinatorial recurrence used in the remainder estimate. -/
theorem homogeneous_recurrence {k : ℕ} (q : Fin k → ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * homogeneous q (r + 1) =
      ∑ e ∈ Nat.antidiagonalTuple k r, (∏ j, q j ^ e j) * ∑ i, ((e i : ℝ) + 1) * q i := by
  unfold homogeneous
  rw [mul_sum]
  calc
    _ = ∑ e ∈ Nat.antidiagonalTuple k (r + 1), ∑ i, (e i : ℝ) * ∏ j, q j ^ e j := by
      apply sum_congr rfl
      intro e he
      rw [← sum_mul, ← Nat.cast_sum, Nat.mem_antidiagonalTuple.mp he, Nat.cast_add, Nat.cast_one]
    _ = ∑ i, ∑ e ∈ Nat.antidiagonalTuple k r, ((e i : ℝ) + 1) * q i * ∏ j, q j ^ e j := by
      rw [sum_comm]
      simp_rw [homogeneous_weight]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring

/-- If all input ratios are nonnegative and at most `qMax`, successive
coefficients have the indicated geometric majorant. -/
theorem homogeneous_step {k : ℕ} {q : Fin k → ℝ} {qMax : ℝ} (h : ∀ i, 0 ≤ q i ∧ q i ≤ qMax)
    (r : ℕ) : homogeneous q (r + 1) ≤ (((r : ℝ) + k) * qMax / (r + 1)) * homogeneous q r := by
  have hr : 0 < (r : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [homogeneous_recurrence]
  have he : ((r : ℝ) + 1) * ((((r : ℝ) + k) * qMax / (r + 1)) * homogeneous q r) =
      ((r : ℝ) + k) * qMax * homogeneous q r := by field_simp
  rw [he, homogeneous, mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => pow_nonneg (h i).1 _)
  calc
    _ ≤ ∑ i, ((e i : ℝ) + 1) * qMax := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (by positivity)
    _ = _ := by rw [← sum_mul, sum_add_distrib, ← Nat.cast_sum, Nat.mem_antidiagonalTuple.mp he]; simp

/-- Absolute values of the Taylor coefficients are bounded by those of the
nonnegative ratios in the input. -/
theorem abs_homogeneous_le {k : ℕ} {z q : Fin k → ℝ} (h : ∀ i, |z i| ≤ q i) (r : ℕ) :
    |homogeneous z r| ≤ homogeneous q r := by
  unfold homogeneous
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [Finset.abs_prod]
  exact prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

end
end Goldbach.DS6.Finite
