import Goldbach.DoubleSieve6GapProduct

/-! Finite signed families with the common model and the centered gap. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

/-- The analytic inputs for one factor of the signed model sum. The mean
belongs to the sharp decomposed factor. The boxed mean belongs to the
opposite whole factor, including its prime atom. -/
structure ModelInput (b : Branch) (t : ℝ) where
  sharp : DSWeight
  mean : ℝ
  boxedMean : ℝ
  decomposed_eq : ∀ X j, b.decomposed X j = rampedWeight b.slot sharp X j
  subinterval : DS5Plan.SubintervalMean sharp b.slot.support mean
  classes : DS5Plan.classEstimate sharp t
  regular : DS5Plan.ProfileRegular b.profile
  uniform : DS5Plan.UniformProfile b.profile (commonCutoff b.slot.other) boxedMean

/-- A positive total coefficient gives the model lower bound required by the
frozen join. The threshold is simultaneous over the finite family. -/
theorem modelLowerBound_of_coefficients {ι : Type} [Fintype ι] (H : DirichletLZerosOnLine)
    (B : ι → Branch) (p : SRParams) (hp : srNu p = 1 / 30) {t margin : ℝ}
    (ht : 1 / 8 < t) (hmargin : 0 < margin) (M : ∀ i, ModelInput (B i) t)
    (hNet : margin ≤ ∑ i, (B i).coefficient * ((M i).mean * (M i).boxedMean)) :
    modelLowerBound B p (margin / 8) := by
  let total := ∑ i, |(B i).coefficient|
  let η := margin / (40 * (total + 1))
  have htotal : 0 ≤ total := sum_nonneg fun i _ => abs_nonneg _
  have hη : 0 < η := by positivity
  have hBudget : 2 * η * total ≤ margin / 20 := by
    calc 2 * η * total ≤ 2 * η * (total + 1) := by gcongr; linarith
      _ = margin / 20 := by dsimp [η]; field_simp; norm_num
  have hAll (i : ι) := ramped_model_product H (B i) p hp ht (M i).decomposed_eq (M i).subinterval
    (M i).classes (M i).regular (M i).uniform η hη
  choose threshold _ hProduct using hAll
  obtain ⟨Xr, _, hr⟩ := ps_log_budget_of 2 (srNu p) 0 (by rw [hp]; norm_num)
  refine ⟨max 32 (max Xr (univ.sup threshold)), by omega, ?_⟩
  intro X hX N hN
  simp only [max_le_iff] at hX
  obtain ⟨hX₃₂, hXr, hXall⟩ := hX
  obtain ⟨_, hEven, _, hlo, hhi⟩ := DoubleSieve3Gap.target_mem hN
  let R := srR₀ X p
  let S := singularTrunc R N
  let U := cutoffOverlap X N
  let c (i : ι) := (B i).coefficient
  let m (i : ι) := (M i).mean * (M i).boxedMean
  let V (i : ι) := (B i).modelValue p X N
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hR : 2 ≤ R := Nat.le_floor (by simpa [R, srR₀] using hr X hXr)
  have hS : 1 ≤ S := singularTrunc_ge_one hR hEven (by omega)
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hU : x X / 5 ≤ U := cutoffOverlap_lower hX₃₂ hlo hhi
  have hU₀ : 0 ≤ U := (by positivity : 0 ≤ x X / 5).trans hU
  have hTerm (i : ι) : |V i - S * (m i * U)| ≤ S * (2 * η * x X) := by
    have hi : threshold i ≤ X := (le_sup (mem_univ i)).trans hXall
    refine (hProduct i X hi N hN).trans ?_
    have h := mul_le_mul_of_nonneg_right hS (mul_nonneg hη.le hx)
    linarith only [h, show S * (2 * η * x X) = 2 * (S * (η * x X)) by ring]
  have hError : |(∑ i, c i * V i) - S * ((∑ i, c i * m i) * U)| ≤
      total * (S * (2 * η * x X)) := by
    have h : S * ((∑ i, c i * m i) * U) = ∑ i, c i * (S * (m i * U)) := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h, ← sum_sub_distrib, show total = ∑ i, |c i| from rfl, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hTerm i) (abs_nonneg _)
  have hmodel : S * (margin * (x X / 5)) ≤ S * ((∑ i, c i * m i) * U) := by
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hU hmargin.le).trans (mul_le_mul_of_nonneg_right hNet hU₀)) hS₀
  have hloss : total * (S * (2 * η * x X)) ≤ S * (margin / 20 * x X) := by
    rw [show total * (S * (2 * η * x X)) = S * ((2 * η * total) * x X) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBudget hx) hS₀
  have hFinal : margin / 8 * x X ≤ ∑ i, c i * V i := by
    have hsigned := neg_abs_le ((∑ i, c i * V i) - S * ((∑ i, c i * m i) * U))
    have hcredit := mul_le_mul_of_nonneg_right hS (mul_nonneg hmargin.le hx)
    nlinarith only [hsigned, hError, hmodel, hloss, hcredit, mul_nonneg hmargin.le hx]
  simpa only [c, V, branch_modelValue_eq_sub] using hFinal

/-- Subtract the model on each exceptional target once the guarded
pointwise comparison supplies the physical sign. -/
theorem centeredGap_of_coefficients {ι : Type} [Fintype ι] (H : DirichletLZerosOnLine)
    (B : ι → Branch) (p : SRParams) (hp : srNu p = 1 / 30) {t margin : ℝ}
    (ht : 1 / 8 < t) (hmargin : 0 < margin) (M : ∀ i, ModelInput (B i) t)
    (hNet : margin ≤ ∑ i, (B i).coefficient * ((M i).mean * (M i).boxedMean))
    (hPhysical : physicalComparison B) :
    centeredGap B p (margin / 8) :=
  ds6_centered_gap_of B p _ hPhysical (modelLowerBound_of_coefficients H B p hp ht hmargin M hNet)

end

end Goldbach.DS6
