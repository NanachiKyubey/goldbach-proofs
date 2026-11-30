import Mathlib

/-!
Premise 2/2 of a cut of `L-goldbach-chen-g3-switched-upper`:
for `1/3 < x1 < 1/2` the edge integral of the switching kernel
`1/x + 1/(1-x)` over `[x1, 1/2]` equals `log ((1 - x1)/x1)`.

Method: the integrand is the derivative of `log x - log (1 - x)` on the
interval (both arguments stay positive there, since `x ≥ x1 > 1/3` and
`1 - x ≥ 1/2`), so the fundamental theorem of calculus for interval
integrals gives `F(1/2) - F(x1) = 0 - (log x1 - log (1 - x1))`, and
`log (1 - x1) - log x1 = log ((1 - x1)/x1)`.
-/

namespace Conjectures.Cuts.Taskc4632fa910d33d245f971933_aux

/-- The switching kernel `1/x + 1/(1-x)` on `[1/3, 1/2]`. -/
private theorem hasDerivAt_primitive (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => Real.log s - Real.log (1 - s))
      ((1 : ℝ) / t + 1 / ((1 : ℝ) - t)) t := by
  have hA : HasDerivAt (fun s : ℝ => Real.log s) ((1 : ℝ) / t) t := by
    simpa [one_div] using Real.hasDerivAt_log ht0.ne'
  have hB : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / ((1 : ℝ) - t)) t := by
    have hinner : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hinner.log (by linarith)
  have h := hA.sub hB
  refine h.congr_deriv ?_
  ring

private theorem integral_kernel (x1 : ℝ) (h1 : (1 / 3 : ℝ) < x1) (h2 : x1 < (1 / 2 : ℝ)) :
    ∫ (x4 : ℝ) in x1..(1 / 2 : ℝ), (1 : ℝ) / x4 + (1 : ℝ) / ((1 : ℝ) - x4) =
      Real.log (((1 : ℝ) - x1) / x1) := by
  have hderiv : ∀ t ∈ Set.uIcc x1 (1 / 2 : ℝ),
      HasDerivAt (fun s : ℝ => Real.log s - Real.log (1 - s))
        ((1 : ℝ) / t + 1 / ((1 : ℝ) - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le h2.le] at ht
    have ht0 : 0 < t := by linarith [h1, ht.1]
    exact hasDerivAt_primitive t ht0 (by linarith [ht.2])
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t + 1 / ((1 : ℝ) - t))
      MeasureTheory.volume x1 (1 / 2 : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le h2.le] at ht
    have ht0 : 0 < t := by linarith [h1, ht.1]
    have ht1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun s : ℝ => (1 : ℝ) / s) t :=
      continuousAt_const.div continuousAt_id ht0.ne'
    have c2 : ContinuousAt (fun s : ℝ => (1 : ℝ) / ((1 : ℝ) - s)) t :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) ht1
    exact c1.add c2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hx1 : 0 < x1 := lt_trans (by norm_num) h1
  have h1x1 : (1 : ℝ) - x1 ≠ 0 := by linarith
  rw [hftc]
  have hhalf : Real.log (1 / 2 : ℝ) - Real.log ((1 : ℝ) - 1 / 2) = 0 := by
    norm_num
  have hlog : Real.log ((1 : ℝ) - x1) - Real.log x1 = Real.log (((1 : ℝ) - x1) / x1) :=
    (Real.log_div h1x1 hx1.ne').symm
  linarith

end Conjectures.Cuts.Taskc4632fa910d33d245f971933_aux

theorem Conjectures.Cuts.Taskc4632fa910d33d245f971933 :
    ∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 < (1 / 2 : ℝ) → ∫ (x4 : ℝ) in x1..(1 / 2 : ℝ), (1 : ℝ) / x4 + (1 : ℝ) / ((1 : ℝ) - x4) = Real.log (((1 : ℝ) - x1) / x1) := by
  intro x1 h1 h2
  exact Conjectures.Cuts.Taskc4632fa910d33d245f971933_aux.integral_kernel x1 h1 h2
