import Goldbach.DoubleSieve6MassBoxes
import Goldbach.DoubleSieve6MassCoefficients
import Goldbach.DoubleSieve6MassQuadrature
import Goldbach.DoubleSieve6MassRound
import Goldbach.DoubleSieve6MassIntegral
import Goldbach.DoubleSieve6MassRuleSymmetry

/-! The directed integer mass interval bounds the frozen reciprocal-density integral. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

noncomputable section

private theorem massRule_node_data {k s : ℕ} {u : MassNode} (hu : u ∈ (massRule k s).nodes) :
    u.numerators.length = k ∧ u.numerators.sum = u.den ∧ ∀ a ∈ u.numerators, 0 < a := by
  simp only [MassRule.nodes, List.mem_flatMap, List.mem_map] at hu
  obtain ⟨b, hb, ns, hns, rfl⟩ := hu
  exact massRule_node_shape hb hns

private theorem massRule_point_pos {n s : ℕ} (u : MassNode) (hu : u ∈ (massRule (n+1) s).nodes) :
    (∀ i : Fin (n+1), 0 < u.point i) ∧ (∑ i : Fin (n+1), u.point i) = 1 := by
  obtain ⟨hlen, hsum, hp⟩ := massRule_node_data hu
  have hmem (i : Fin (n+1)) : u.numerators[i.val]! ∈ u.numerators := by
    have hi : i.val < u.numerators.length := by rw [hlen]; exact i.isLt
    rw [getElem!_pos u.numerators i.val hi]
    exact List.getElem_mem _
  have hden : 0 < u.den := by rw [← hsum]; exact (hp _ (hmem 0)).trans_le (List.le_sum_of_mem (hmem 0))
  constructor
  · intro i
    exact div_pos (Nat.cast_pos.mpr (hp _ (hmem i))) (Nat.cast_pos.mpr hden)
  · have hsum' : (∑ i : Fin (n+1), u.numerators[i.val]!) = u.den := by
      rw [← List.sum_ofFn, show List.ofFn (fun i : Fin (n+1) => u.numerators[i.val]!) = u.numerators by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi hi'
          rw [List.getElem_ofFn]
          exact getElem!_pos u.numerators i hi', hsum]
    simp only [MassNode.point, ← sum_div, ← Nat.cast_sum, hsum']
    exact div_self (Nat.cast_ne_zero.mpr hden.ne')

private theorem baryDensity_positive {k : ℕ} (_h : 1 ≤ k) {v : Fin k → Fin k → ℝ} {w : Fin k → ℝ}
    (hv : ∀ j i, 0 < v j i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    0 < baryDensity v w := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h₁
    have he : ∀ j, w j = 0 := fun j => le_antisymm (h₁ j) (hw j)
    simp [he] at hsum
  unfold baryDensity
  apply inv_pos.mpr
  exact prod_pos fun i _ => sum_pos' (fun j _ => mul_nonneg (hw j) (hv j i).le)
    ⟨j, mem_univ _, mul_pos hj (hv _ _)⟩

private theorem check_gap_pos {T : MassInput} {rule : MassRule} {r lo hi : ℕ}
    (h : T.check rule r lo hi = true) : (r + T.columns.length) * T.ratios.max?.getD 0 < (r + 1) * ratioUnit := by
  by_contra! hn
  have hg : (r + 1) * ratioUnit - (r + T.columns.length) * T.ratios.max?.getD 0 = 0 := Nat.sub_eq_zero_of_le hn
  simp [MassInput.check, MassInput.bounds, hg] at h

private theorem cubatureError_cast {T : MassInput} {n s : ℕ} (hT : T.WellShaped (n+1))
    {lo hi : ℕ} (h : T.check (massRule (n+1) s) (2*s+2) lo hi = true)
    (hExact : ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1)) :
    let rule := massRule (n+1) s
    let r := 2*s+2
    let q := T.ratios
    let gap := (r + 1) * ratioUnit - (r + T.columns.length) * q.max?.getD 0
    let factor := ratioUnit ^ r * gap * T.midpoints.prod
    let errNum := (rule.weightDen + rule.variation) * (geomCoeff q r * ratioUnit * (r + 1)) *
      (2 * T.unitDen) ^ T.columns.length * massUnit + rule.variation * factor
    let (pos, neg) := T.quadrature rule
    |(massUnit : ℝ) * barycentricMean (baryDensity (T.vertices (k := n+1))) -
      (((pos * factor : ℕ) : ℝ) - (neg * factor : ℕ)) / (rule.weightDen * factor : ℕ)| ≤
        (errNum : ℝ) / (rule.weightDen * factor : ℕ) := by
  let k := n+1
  let rule := massRule k s
  let R := rule.cubature k
  let r := 2*s+2
  let mx := T.ratios.max?.getD 0
  let qMax : ℝ := (mx : ℝ) / ratioUnit
  let gap := (r + 1) * ratioUnit - (r + k) * mx
  let factor := ratioUnit ^ r * gap * T.midpoints.prod
  let M := T.midpoints.prod
  let W := rule.weightDen
  let A := rule.variation
  let hcoef := geomCoeff T.ratios r
  have hW : 0 < W := by simp [W, rule, massRule]; positivity
  have hgap' := check_gap_pos h
  have hgap : 0 < gap := Nat.sub_pos_of_lt (by simpa only [hT.columns] using hgap')
  have hmid : 0 < M := by
    have hproduct : (0 : ℝ) < ∏ i : Fin k, T.center i := prod_pos fun i _ => T.center_pos hT i
    have hU : (0 : ℝ) < T.unitDen := Nat.cast_pos.mpr hT.unit_pos
    rw [T.centers_product hT, lt_div_iff₀ (by positivity), zero_mul] at hproduct
    exact_mod_cast hproduct
  have hGapR : (gap : ℝ) = ((r : ℝ) + 1) * ratioUnit - ((r : ℝ) + k) * mx := by
    change (↑((r + 1) * ratioUnit - (r + k) * mx) : ℝ) = _
    rw [Nat.cast_sub (show (r+k)*mx ≤ (r+1)*ratioUnit from by simpa only [hT.columns] using hgap'.le)]
    push_cast
    simp [r, k, mx]
  have hMax : ∀ i : Fin k, T.radius i ≤ qMax := by
    intro i
    have hm : radiusNum T i ∈ T.ratios := by rw [T.ratios_eq hT]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have he := List.max?_eq_some_max (List.ne_nil_of_mem hm)
    have hle : radiusNum T i ≤ mx := by simpa only [mx, he, Option.getD_some] using List.le_max_of_mem hm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  have hgs : (0 : ℝ) < gap := Nat.cast_pos.mpr hgap
  have hrat : ((r : ℝ) + k) * qMax / (r+1) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    unfold qMax
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [hgs, hGapR]
  have hqMax : qMax < 1 := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have he : qMax ≤ ((r : ℝ)+k) * qMax / (r+1) := by
      rw [le_div_iff₀ (by positivity), mul_comm qMax]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact he.trans_lt hrat
  have hNodes : ∀ j, (∀ i, 0 ≤ R.node j i) ∧ (∑ i, R.node j i) = 1 := by
    intro j
    have hn := massRule_point_pos rule.nodes[j.val] (List.getElem_mem _)
    exact ⟨fun i => (hn.1 i).le, hn.2⟩
  have hRadius : ∀ j i : Fin k, |1 - T.vertices j i / T.center i| ≤ T.radius i := T.radius_contains hT
  let E : ℝ := (∏ i : Fin k, T.center i)⁻¹ *
    (homogeneous (T.radius (k := k)) r / (1 - ((r : ℝ) + k) * qMax / (r+1)))
  have hE : E = ((2 * T.unitDen : ℕ) : ℝ) ^ k * (hcoef : ℝ) * ratioUnit * (r + 1) / factor := by
    have hCoeff : homogeneous (T.radius (k := k)) r = (hcoef : ℝ) / (ratioUnit : ℝ) ^ r := by
      change homogeneous (fun i : Fin k => (radiusNum T i : ℝ) / ratioUnit) r =
        (geomCoeff T.ratios r : ℝ) / (ratioUnit : ℝ)^r
      rw [T.ratios_eq hT]
      exact (geomCoeff_sound (radiusNum (k := k) T) ratioUnit r).symm
    have hRatioDen : 1 - ((r : ℝ) + k) * qMax / (r+1) = (gap : ℝ) / ((ratioUnit : ℝ) * (r+1)) := by
      rw [hGapR]
      unfold qMax
      field_simp
    dsimp only [E]
    rw [T.centers_product hT, hCoeff, hRatioDen, inv_div]
    simp only [factor, Nat.cast_mul, Nat.cast_pow]
    have hM : (0 : ℝ) < T.midpoints.prod := Nat.cast_pos.mpr hmid
    field_simp
    ring
  have hEnn : 0 ≤ E := by rw [hE]; positivity
  have hErr : |barycentricMean (baryDensity (T.vertices (k := k))) - R.eval (baryDensity T.vertices)| ≤
      (1 + R.variation) * E := by
    have hEx : R.Exact (r-1) := by simpa [r] using hExact
    exact R.reciprocal_error hEx T.vertices T.center T.radius (T.vertices_pos hT) (T.center_pos hT)
      hNodes hRadius hMax (by positivity) hqMax hrat
  have hProd : ∀ u ∈ rule.nodes, u.numerators.length = k ∧ 0 < nodeProduct u.numerators T.columns := by
    intro u hu
    have hs := massRule_node_data hu
    refine ⟨hs.1, ?_⟩
    have hp := massRule_point_pos u hu
    have hpos := baryDensity_positive (by omega : 1 ≤ k) (T.vertices_pos hT) (fun j => (hp.1 j).le) hp.2
    rw [T.nodeValue_eq hT u hs.1] at hpos
    by_contra! hzero
    have hz : nodeProduct u.numerators T.columns = 0 := by omega
    simp [hz] at hpos
  have hScaled := T.scaled_quadrature_error hT hW hProd hEnn hErr
  rw [hE] at hScaled
  cases hh : T.quadrature rule with
  | mk p q =>
    rw [hh] at hScaled
    have hFactor : (0 : ℝ) < factor := by exact_mod_cast (show 0 < factor by dsimp [factor]; positivity)
    have hW' : (0 : ℝ) < W := Nat.cast_pos.mpr hW
    simp only [show T.columns.length = k from hT.columns, show T.quadrature (massRule (n+1) s) = (p,q) from hh]
    change |(massUnit : ℝ) * barycentricMean (baryDensity (T.vertices (k := k))) -
        (((p * factor : ℕ) : ℝ) - (q * factor : ℕ)) / (W * factor : ℕ)| ≤ _
    rw [show (((p * factor : ℕ) : ℝ) - (q * factor : ℕ)) / (W * factor : ℕ) =
        ((p : ℝ) - q) / W by push_cast; field_simp]
    have hS : |(massUnit : ℝ) * barycentricMean (baryDensity (T.vertices (k := k))) - ((p : ℝ) - q) / W| ≤
        (massUnit : ℝ) * ((1 + (A : ℝ) / W) *
          (((2 * T.unitDen : ℕ) : ℝ) ^ k * (hcoef : ℝ) * ratioUnit * (r + 1) / factor)) + (A : ℝ) / W := hScaled
    apply hS.trans_eq
    change _ = (↑((W + A) * (hcoef * ratioUnit * (r + 1)) * (2 * T.unitDen)^k * massUnit + A * factor) : ℝ) /
      (W * factor : ℕ)
    push_cast
    field_simp

/-- End-to-end mass validation given the checked moment rules and the chart
volume identity. The latter is produced by the affine and determinant checks. -/
theorem massRow_sound {n : ℕ} (row : MassRow)
    (hshape : row.input.shapeCheck (n+1) = true) (hcheck : row.check (n+1) = true)
    (hden : 0 < row.input.volumeDen)
    (hExact : ((massRule (n+1) row.order).cubature (n+1)).Exact (2*row.order+1))
    {mass : ℝ} (hMass : mass = (row.input.volumeNum : ℝ) / row.input.volumeDen *
      barycentricMean (baryDensity (row.input.vertices (k := n+1)))) :
    (row.low : ℝ) / massUnit ≤ mass ∧ mass ≤ (row.high : ℝ) / massUnit := by
  let T := row.input
  have hT := MassInput.shapeCheck_sound hshape
  have hmid : 0 < T.midpoints.prod := by
    have h := prod_pos (s := univ) (f := fun i : Fin (n+1) => T.center i) (fun i _ => T.center_pos hT i)
    have hU : (0 : ℝ) < T.unitDen := Nat.cast_pos.mpr hT.unit_pos
    rw [T.centers_product hT, lt_div_iff₀ (by positivity), zero_mul] at h
    exact_mod_cast h
  have hAvg : 0 ≤ barycentricMean (baryDensity (T.vertices (k := n+1))) := by
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg (isClosed_positiveSimplex n 1).measurableSet
    intro x hx
    apply (baryDensity_positive (show 1 ≤ n+1 by omega) (T.vertices_pos hT) ?_ ?_).le
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [fillSimplex] using sub_nonneg.mpr hx.2
      · simpa [fillSimplex] using hx.1 j
    · rw [Fin.sum_univ_castSucc]
      simp [fillSimplex]
  exact MassInput.bounds_of_scaled_error hcheck (by simp [massRule]; positivity) hden hmid hAvg hMass
    (cubatureError_cast hT hcheck hExact)

end
end Goldbach.DS6.Finite
