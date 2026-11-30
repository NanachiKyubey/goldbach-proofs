import Mathlib

/-!
# L-goldbach-cut-ff25738d204f1923647043b7

One-sided lower bound for the two-target weighted convolution on n-2 and n.

The weight used in the statement is `w m = if Nat.Prime m then Real.log m else 0`,
which is nonnegative for every natural number `m`: if `m` is prime then `2 ≤ m`,
so `1 ≤ (m : ℝ)` and `0 ≤ Real.log m`, and otherwise the weight is `0`.
Every summand of the double sum is a product of two such weights, hence nonnegative,
so the whole sum is `≥ 0 ≥ -1` for every `x2`, with no size, parity or congruence
hypothesis needed.  The existential is therefore witnessed by `x1 = 0`.

Self-contained: no analytic input, no community module needed.
-/

namespace Conjectures.Cuts.Taskff25738d204f1923647043b7_aux

/-- The weight of the statement. -/
noncomputable def w (m : ℕ) : ℝ := if Nat.Prime m then Real.log ↑m else 0

lemma w_eq (m : ℕ) :
    (fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) m = w m := rfl

lemma w_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split_ifs with h
  · have hm1 : (1 : ℕ) ≤ m := by
      have hm2 : 2 ≤ m := h.two_le
      omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact Real.log_nonneg hmR
  · exact le_rfl

lemma sum_nonneg (x2 : ℕ) :
    0 ≤ ∑ x6 ∈ Finset.Icc (1 : ℕ) x2 with
        Nat.Prime x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6,
      ∑ x7 ∈ Finset.range (2 : ℕ),
        (fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) x6 *
          (fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ))
            (x2 + (2 : ℕ) * x7 - (2 : ℕ) - x6) := by
  refine Finset.sum_nonneg ?_
  intro x6 _
  refine Finset.sum_nonneg ?_
  intro x7 _
  rw [w_eq, w_eq]
  exact mul_nonneg (w_nonneg x6) (w_nonneg (x2 + (2 : ℕ) * x7 - (2 : ℕ) - x6))

end Conjectures.Cuts.Taskff25738d204f1923647043b7_aux

theorem Conjectures.Cuts.Taskff25738d204f1923647043b7 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) →
      (-1 : ℝ) ≤ ∑ x6 ∈ Finset.Icc (1 : ℕ) x2 with
          Nat.Prime x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6,
        ∑ x7 ∈ Finset.range (2 : ℕ),
          (fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) x6 *
            (fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ))
              (x2 + (2 : ℕ) * x7 - (2 : ℕ) - x6) := by
  refine ⟨0, fun x2 _ _ _ => ?_⟩
  have h := Conjectures.Cuts.Taskff25738d204f1923647043b7_aux.sum_nonneg x2
  linarith
