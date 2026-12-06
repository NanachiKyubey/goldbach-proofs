import Goldbach.DoubleSieve5TypeI2ShellCharts
import Goldbach.DoubleSieve5TypeI2ShellSpectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

def chartHeight (X q : ℕ) (β : ℝ) : ℝ := (q : ℝ) * (1 + x X * |β|)

theorem wideCentre_bounds {X : ℕ} (i : wideCentres X) :
    1 ≤ i.val.1 ∧ i.val.1 ≤ Q X ∧ i.val.2.1 < i.val.1 ∧ i.val.2.1.Coprime i.val.1 ∧
      i.val.2.2 ∈ Finset.Icc (-1 : ℤ) 1 := by
  have hi := i.property
  simp only [wideCentres, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hi
  exact ⟨hi.1.1.1, hi.1.1.2, hi.2.1, hi.2.2, Finset.mem_Icc.mpr hi.1.2.2⟩

theorem wideCell_arc {X : ℕ} {R α : ℝ} (i : wideCentres X) (h : α ∈ wideCell X R i.val) :
    ArcWide X α ⟨i.val.1, i.val.2.1, α - centre i.val, i.val.2.2⟩ := by
  obtain ⟨hq, hQ, hn, hc, _⟩ := wideCentre_bounds i
  refine ⟨hq, hQ, hn, hc, h.1, ?_⟩
  dsimp [centre]
  ring

theorem arc_height_bounds {X : ℕ} {α : ℝ} {d : ArcData} (hx : 0 < x X) (h : ArcWide X α d) :
    1 ≤ B X d ∧ B X d ≤ 3 * Real.sqrt (x X) := by
  obtain ⟨hq, hQ, _, _, hβ, _⟩ := h
  have hq' : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hs := Real.sqrt_pos.mpr hx
  have hqs : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hp : (d.q : ℝ) * (x X * |d.β|) ≤ 2 * Real.sqrt (x X) := calc
    _ ≤ (d.q : ℝ) * (x X * (2 / ((d.q : ℝ) * Real.sqrt (x X)))) := by gcongr
    _ = 2 * Real.sqrt (x X) := by
      field_simp
      nlinarith only [Real.sq_sqrt hx.le]
  rw [B, mul_add, mul_one]
  constructor
  · exact (Nat.one_le_cast.mpr hq).trans (le_add_of_nonneg_right (by positivity))
  · linarith only [hqs, hp]

def offsetSet (i : ℕ × ℕ × ℤ) (U : Set ℝ) : Set ℝ :=
  (fun β => β + centre i) ⁻¹' U

theorem setIntegral_offset (i : ℕ × ℕ × ℤ) (U : Set ℝ) (g : ℝ → ℝ) :
    (∫ α in U, g (α - centre i)) = ∫ β in offsetSet i U, g β := by
  let f : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (centre i)
  have h := (measurePreserving_add_right (volume : Measure ℝ) (centre i)).setIntegral_preimage_emb
    f.measurableEmbedding (fun α => g (α - centre i)) U
  simpa only [offsetSet, add_sub_cancel_right] using h.symm

theorem sum_wideCentres_le (X : ℕ) (f : ℕ → ℕ → ℤ → ℝ)
    (hf : ∀ q a j, 0 ≤ f q a j) :
    (∑ i : wideCentres X, f i.val.1 i.val.2.1 i.val.2.2) ≤
      ∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ Finset.range q,
        ∑ j ∈ Finset.Icc (-1 : ℤ) 1, f q a j := by
  classical
  rw [show (Finset.univ : Finset (wideCentres X)) = (wideCentres X).attach by ext i; simp,
    Finset.sum_attach (wideCentres X) (fun i => f i.1 i.2.1 i.2.2)]
  unfold wideCentres
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.sum_product]
  have he (a : ℕ) :
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1, if a < q ∧ a.Coprime q then f q a j else 0) =
        if a < q ∧ a.Coprime q then ∑ j ∈ Finset.Icc (-1 : ℤ) 1, f q a j else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.1)
    (fun a _ _ => Finset.sum_nonneg fun j _ => hf q a j)

/-- The reciprocal square of a linear height has an integrable envelope on the offset interval. -/
theorem integral_height_kernel_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∫ t in Set.Icc (-1 : ℝ) 1, (c + d * |t|)⁻¹ ^ 2) ≤ 2 / (d * c) := by
  let f := fun t : ℝ => (c + d * |t|)⁻¹ ^ (2 : ℕ)
  let g := fun t : ℝ => (c + d * t)⁻¹ ^ (2 : ℕ)
  have hfc : Continuous f := by
    apply Continuous.pow _ _
    exact (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
      (fun t => (add_pos_of_pos_of_nonneg hc (mul_nonneg hd.le (abs_nonneg _))).ne')
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < c + d * t := fun t ht =>
    add_pos_of_pos_of_nonneg hc (mul_nonneg hd.le ht.1)
  have hfg : (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp [f, g, abs_of_nonneg ht.1]
  have hneg : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := f)
    simpa [f, abs_neg] using h.symm
  have hder (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℝ => -d⁻¹ * (c + d * z)⁻¹) (g t) t := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h := (((hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul d)).inv
      (hpos t ht).ne').const_mul (-d⁻¹)
    change HasDerivAt (fun z : ℝ => -d⁻¹ * (c + d * z)⁻¹)
      (-d⁻¹ * (-(0 + d * 1) / (c + d * t) ^ 2)) t at h
    have he : -d⁻¹ * (-(0 + d * 1) / (c + d * t) ^ 2) = g t := by
      dsimp [g]
      field_simp [hd.ne', (hpos t ht).ne']
      ring
    rwa [he] at h
  have hgc : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun t ht => (hpos t ht).ne')).pow _
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hgc
  change (∫ t in Set.Icc (-1 : ℝ) 1, f t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (-1) 0)
      (hfc.intervalIntegrable 0 1), hneg, hfg, hg]
  have hn : 0 ≤ d⁻¹ * (c + d)⁻¹ := by positivity
  rw [div_eq_mul_inv, mul_inv]
  simp only [mul_zero, add_zero, mul_one, neg_mul, sub_neg_eq_add]
  nlinarith only [hn]
  
end

end Goldbach.DoubleSieve5TypeI2Shell
