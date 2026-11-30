import GBLinnikTransferEvents
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
namespace GBLinnikTransfer

/-- Chernoff conversion on the *same restricted measure* used for the transfer moment.
In particular, the public dyadic arcs may be removed before taking the moment. -/
theorem chernoff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (t c C : ℝ) (ht : 0 < t)
    (hI : Integrable (fun x => Real.exp (t*g x)) μ)
    (hC : (∫ x, Real.exp (t*g x) ∂μ) ≤ C) :
    μ.real {x | c ≤ g x} ≤ C * Real.exp (-t*c) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x : α => (Real.exp_pos (t*g x)).le)) hI
    (Real.exp (t*c))
  have hs : {x | Real.exp (t*c) ≤ Real.exp (t*g x)} = {x | c ≤ g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    exact mul_le_mul_iff_right₀ ht
  rw [hs] at hm
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hm.trans hC)

/-- Exact one-index normalization used in the Fejér-3 threshold. -/
theorem normalized_threshold (L : ℕ) (hL : 2 < L) (X c : ℝ) :
    c ≤ X/((L-2:ℕ):ℝ) ↔ ((L-2:ℕ):ℝ)*c ≤ X := by
  have hp : (0:ℝ) < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0 < L-2 by omega)
  simpa only [mul_comm] using (le_div_iff₀ hp : c ≤ X/((L-2:ℕ):ℝ) ↔ _)

#print axioms chernoff
#print axioms normalized_threshold

end GBLinnikTransfer
