import Goldbach.DoubleSieve5ChambersAuxSimplex
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Affine change of variables and the cell scaling in the frozen
eliminated-coordinate integral. -/

namespace Goldbach.DS5Chambers

open DS5Plan Finset MeasureTheory Set
open scoped Classical

noncomputable section

/-- Affine substitution in product Lebesgue measure on the free
coordinates. The integrals can use any measurable domain. -/
theorem integral_affine_image {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (b : Fin n → ℝ) (hA : LinearMap.det A ≠ 0) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ y in (fun x => A x + b) '' s, f y) =
      |LinearMap.det A| * ∫ x in s, f (A x + b) := by
  let el := (A.equivOfDetNeZero hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let er := MeasurableEquiv.addRight b
  let e := el.trans er
  have hr : Measure.map er volume = volume := (measurePreserving_add_right volume b).map_eq
  have hmap : Measure.map e volume = ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume := by
    change Measure.map (er ∘ A) volume = _
    rw [← Measure.map_map er.measurable A.continuous_on_pi.measurable,
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hA, Measure.map_smul, hr]
  have hmeas : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
  let F := (e '' s).indicator f
  have htrans : (fun x => F (e x)) = s.indicator (fun x => f (e x)) := by
    funext x
    have hx : e x ∈ e '' s ↔ x ∈ s := by
      constructor
      · rintro ⟨y, hy, h⟩
        rwa [e.injective h] at hy
      · exact fun h => ⟨x, h, rfl⟩
    simp only [F, Set.indicator_apply, hx]
  have habs : 0 < |LinearMap.det A| := abs_pos.mpr hA
  change (∫ y in e '' s, f y) = |LinearMap.det A| * ∫ x in s, f (e x)
  calc
    _ = ∫ y, F y := (integral_indicator hmeas).symm
    _ = |LinearMap.det A| * ∫ y, F y ∂Measure.map e volume := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]
      rw [← mul_assoc, mul_inv_cancel₀ habs.ne', one_mul]
    _ = _ := by rw [integral_map_equiv, htrans, integral_indicator hs]

/-- Volume of any nondegenerate affine simplex in the free coordinates. -/
theorem affine_simplex_volume {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (b : Fin n → ℝ) (hA : LinearMap.det A ≠ 0) :
    volume.real ((fun x => A x + b) '' positiveSimplex n 1) =
      |LinearMap.det A| / n.factorial := by
  have h := integral_affine_image A b hA (isClosed_positiveSimplex n 1).measurableSet (fun _ => 1)
  simpa [positiveSimplex_volume, div_eq_mul_inv] using h

/-- The integral of an affine coordinate on any nondegenerate affine
simplex. Its constant value at the first vertex and its increments to the
remaining vertices are the supplied `v₀` and `a`. -/
theorem affine_simplex_first {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (b : Fin n → ℝ) (hA : LinearMap.det A ≠ 0) (f : (Fin n → ℝ) → ℝ)
    (v₀ : ℝ) (a : Fin n → ℝ)
    (hf : ∀ x, f (A x + b) = v₀ + ∑ i, a i * x i) :
    (∫ y in (fun x => A x + b) '' positiveSimplex n 1, f y) =
      |LinearMap.det A| * (v₀ / n.factorial + (∑ i, a i) / ((n + 1).factorial : ℝ)) := by
  let s := positiveSimplex n 1
  have hi (i : Fin n) : IntegrableOn (fun x : Fin n → ℝ => a i * x i) s := by
    have hc : Continuous (fun x : Fin n → ℝ => a i * x i) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_positiveSimplex n 1)
  have hz (i : Fin n) : (∫ x : Fin n → ℝ in s, x i) = 1 / ((n + 1).factorial : ℝ) := by
    simpa [s, fillSimplex] using positiveSimplex_first i.castSucc
  have hp : volume s < ⊤ := (isCompact_positiveSimplex n 1).measure_lt_top
  rw [integral_affine_image A b hA (isClosed_positiveSimplex n 1).measurableSet]
  congr 1
  simp_rw [hf]
  have hc : Integrable (fun _ : Fin n → ℝ => v₀) (volume.restrict s) := integrableOn_const hp.ne
  rw [integral_add hc (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hi i), setIntegral_const, smul_eq_mul, positiveSimplex_volume]
  simp_rw [integral_const_mul, hz, ← sum_mul]
  ring

/-- The affine map from the free fractional coordinates back to the
corresponding prime cells. -/
def cellRescale {n : ℕ} (H : ℕ) (b : Fin (n + 1) → ℕ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ((b i.castSucc : ℝ) + u i) / H

theorem closeSlice_cellRescale {n H r : ℕ} (hH : 0 < H) (b : Fin (n + 1) → ℕ)
    (hb : (∑ i, b i) + r = H) (u : Fin n → ℝ) (i : Fin (n + 1)) :
    closeSlice (cellRescale H b u) i = ((b i : ℝ) + fillSimplex (r : ℝ) u i) / H := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [closeSlice, Fin.lastCases_last, fillSimplex, cellRescale, ← Finset.sum_div,
      sum_add_distrib]
    have h : (∑ j : Fin n, (b j.castSucc : ℝ)) + (b (Fin.last n) : ℝ) + (r : ℝ) = H := by
      exact_mod_cast (show (∑ j : Fin n, b j.castSucc) + b (Fin.last n) + r = H by
        rw [← Fin.sum_univ_castSucc]; exact hb)
    have hH' : (H : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hH)
    field_simp [hH']
    linarith
  · simp [closeSlice, fillSimplex, cellRescale]

/-- The factor `H` in the paper's cell integral, before division by the
factorial or the equal-label multiplicity. -/
theorem integral_cellRescale {n H r : ℕ} (hH : 0 < H) (b : Fin (n + 1) → ℕ)
    (hb : (∑ i, b i) + r = H) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (f : (Fin (n + 1) → ℝ) → ℝ) :
    (∫ y in cellRescale H b '' s, f (closeSlice y) / ∏ i, closeSlice y i) =
      (H : ℝ) * ∫ u in s, f (closeSlice (cellRescale H b u)) /
        ∏ i, ((b i : ℝ) + fillSimplex (r : ℝ) u i) := by
  let A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := (H : ℝ)⁻¹ • LinearMap.id
  let v := fun i : Fin n => (b i.castSucc : ℝ) / H
  have he : cellRescale H b = fun x => A x + v := by
    funext x i
    change ((b i.castSucc : ℝ) + x i) / H = (H : ℝ)⁻¹ * x i + (b i.castSucc : ℝ) / H
    ring
  have hd : LinearMap.det A = ((H : ℝ) ^ n)⁻¹ := by
    simp [A, LinearMap.det_smul, inv_pow]
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hdet : LinearMap.det A ≠ 0 := by rw [hd]; positivity
  have hD : |LinearMap.det A| = ((H : ℝ) ^ n)⁻¹ := by
    rw [hd, abs_of_pos (by positivity)]
  rw [he, integral_affine_image A v hdet hs, ← he, hD]
  simp_rw [show ∀ x, A x + v = cellRescale H b x from fun x => (congrFun he x).symm]
  have he' (u : Fin n → ℝ) :
      f (closeSlice (cellRescale H b u)) / ∏ i, closeSlice (cellRescale H b u) i =
        (H : ℝ) ^ (n + 1) * (f (closeSlice (cellRescale H b u)) /
          ∏ i, ((b i : ℝ) + fillSimplex (r : ℝ) u i)) := by
    simp only [closeSlice_cellRescale hH b hb u, Finset.prod_div_distrib, Finset.prod_const,
      card_univ, Fintype.card_fin, div_div_eq_mul_div, mul_div_assoc, mul_comm]
  simp_rw [he', integral_const_mul, pow_succ, ← mul_assoc]
  rw [inv_mul_cancel₀ (ne_of_gt (pow_pos hH' _)), one_mul]

end

end Goldbach.DS5Chambers
