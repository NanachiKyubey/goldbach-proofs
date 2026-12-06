import Goldbach.DoubleSieve6MassGeometry
import Goldbach.DoubleSieve6MassIntegral

/-! Match mass rows to the vertex dictionary used for the chamber checks. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

/-- Test equality of the two representations by cross multiplication. -/
def MassInput.matchCheck {n : ℕ} (T : MassInput) (S : Simplex n) (g : Grid) : Bool :=
  decide (0 < T.unitDen) && (List.finRange (n+1)).all fun j =>
    decide (0 < (S j).den) && (List.finRange (n+1)).all fun i =>
      decide ((S j).num i * T.unitDen =
        (g.denominator * (S j).den) * (T.columns[i.val]!).getD j.val 0)

theorem MassInput.matchCheck_sound {n : ℕ} {T : MassInput} {S : Simplex n} {g : Grid}
    (hg : 0 < g.denominator) (h : T.matchCheck S g = true) :
    ∀ j i, (S j).coordinates g i = T.vertices j i := by
  simp only [MassInput.matchCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  intro j i
  unfold Point.coordinates MassInput.vertices
  have hG : (0 : ℝ) < g.denominator := Nat.cast_pos.mpr hg
  have hP : (0 : ℝ) < (S j).den := Nat.cast_pos.mpr (h.2 j).1
  have hU : (0 : ℝ) < T.unitDen := Nat.cast_pos.mpr h.1
  apply (div_eq_div_iff (mul_ne_zero hG.ne' hP.ne') hU.ne').mpr
  rw [mul_comm _ ((g.denominator : ℝ) * (S j).den)]
  exact_mod_cast (h.2 j).2 i

theorem MassInput.volumeCheck_pos {T : MassInput} {n : ℕ} (h : T.volumeCheck n = true) :
    0 < T.volumeDen := by
  simp only [MassInput.volumeCheck, decide_eq_true_eq] at h
  have hl : 0 < T.volumeNum * (T.unitDen^n * n.factorial) := by
    have := h.1
    have := h.2.1
    positivity
  by_contra! hn
  have he : T.volumeDen = 0 := by omega
  rw [he, zero_mul] at h
  exact hl.ne' h.2.2

private theorem MassInput.volumeCheck_det {T : MassInput} {n : ℕ} (h : T.volumeCheck n = true) :
    (vertexMatrix (fun j (i : Fin n) => T.vertices j i.castSucc) (Fin.last n)).det ≠ 0 := by
  simp only [MassInput.volumeCheck, decide_eq_true_eq] at h
  let v : Fin (n+1) → Fin n → ℕ := fun j i => (T.columns[i.val]!).getD j.val 0
  let B := determinant n (vertexDiff v)
  have hU : (0 : ℝ) < T.unitDen := Nat.cast_pos.mpr h.1
  have hnum : 0 < T.volumeNum := h.2.1
  have hnat : 0 < T.volumeNum * (T.unitDen ^ n * n.factorial) := by
    have := h.1
    positivity
  have hAbs : 0 < laneAbs B := by
    by_contra! hn
    have hz : laneAbs B = 0 := by omega
    have he : T.volumeNum * (T.unitDen^n * n.factorial) = T.volumeDen * laneAbs B := h.2.2
    rw [hz, mul_zero] at he
    exact hnat.ne' he
  have hdet : (B.value : ℝ) ≠ 0 := by
    intro hzero
    have h := laneAbs_eq B
    rw [hzero, abs_zero] at h
    exact (Nat.cast_ne_zero.mpr hAbs.ne') h
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ((vertexDiff v i j).value : ℝ)
  have he : vertexMatrix (fun j (i : Fin n) => T.vertices j i.castSucc) (Fin.last n) = (T.unitDen : ℝ)⁻¹ • W := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    simp [vertexMatrix, MassInput.vertices, v, W, vertexDiff, div_eq_mul_inv]
    ring
  rw [he, Matrix.det_smul, Fintype.card_fin, ← determinant_value]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hU.ne')) hdet

/-- Once the checks agree on the simplex, the mass integral in the frozen
chart is its checked volume times the normalized cubature expectation. -/
theorem MassInput.chart_mass_eq {T : MassInput} {n : ℕ} {g : Grid} {t : ℚ} {S : Simplex n}
    (hg : g.Valid t) (hV : T.volumeCheck n = true) (hc : T.matchCheck S g = true)
    (hs : ∀ j, (S j).sortedCheck g = true) :
    (∫ x in S.hull g, density x) = (T.volumeNum : ℝ) / T.volumeDen * barycentricMean (baryDensity (T.vertices (k := n+1))) := by
  have hmatch := MassInput.matchCheck_sound hg.denominator_pos hc
  have hClose (j : Fin (n+1)) : ∑ i, T.vertices j i = 1 := by
    simp_rw [← hmatch]
    exact (Point.sortedCheck_sound hg (hs j)).2.1
  have hf : S.free g = fun j (i : Fin n) => T.vertices j i.castSucc := funext fun j => funext fun i => hmatch j i.castSucc
  have hf' : (T.simplex g).free g = S.free g := by
    funext j i
    exact (T.coordinates_eq hg.denominator_pos j i.castSucc).trans (hmatch j i.castSucc).symm
  have hv := T.volumeCheck_sound (g := g) hg.denominator_pos hV
  rw [Simplex.hull, hf'] at hv
  rw [Simplex.hull, hf, simplex_density_integral T.vertices hClose (T.volumeCheck_det hV), ← hf, hv]

end Goldbach.DS6.Finite
