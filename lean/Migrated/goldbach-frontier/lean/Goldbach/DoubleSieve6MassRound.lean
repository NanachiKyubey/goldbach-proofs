import Goldbach.DoubleSieve6MassCompute
import Goldbach.DoubleSieve5ChambersAuxRound

/-! Directed vertex-simplex mass rounding, in the same integer units as the replay. -/

namespace Goldbach.DS6.Finite

open DS5Chambers

/-- After scaling by its positive volume, an enclosure of the normalized
mean rounds outward using only natural division and saturated subtraction. -/
theorem mass_round_sound {p n err scale volNum volDen Q : ℕ} (hscale : 0 < scale) (hvolDen : 0 < volDen)
    (hQ : 0 < Q) {avg mass : ℝ} (havg : 0 ≤ avg) (hm : mass = (volNum : ℝ) / volDen * avg)
    (h : |Q * avg - ((p : ℝ) - n) / scale| ≤ (err : ℝ) / scale) :
    ((↑((p - (n + err)) * volNum / (scale * volDen)) : ℝ) / Q ≤ mass) ∧
      mass ≤ (↑(upDiv ((p + err - n) * volNum) (scale * volDen)) : ℝ) / Q := by
  have hS : (0 : ℝ) < scale := by exact_mod_cast hscale
  have hV : (0 : ℝ) < volDen := by exact_mod_cast hvolDen
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hD : 0 < scale * volDen := Nat.mul_pos hscale hvolDen
  have ⟨hlo, hhi⟩ := abs_le.mp h
  have hmlo : ((p : ℝ) - (n + err)) / scale ≤ Q * avg := by
    simp only [div_eq_mul_inv, sub_mul, add_mul] at hlo ⊢
    linarith only [hlo]
  have hmhi : (Q : ℝ) * avg ≤ (((p : ℝ) + err) - n) / scale := by
    simp only [div_eq_mul_inv, sub_mul, add_mul] at hhi ⊢
    linarith only [hhi]
  have hvol : (0 : ℝ) ≤ (volNum : ℝ) / volDen := by positivity
  constructor
  · by_cases hsub : n + err ≤ p
    · rw [div_le_iff₀ hQ']
      apply (floorDiv_le hD).trans
      simp only [Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_add]
      rw [hm, show ((volNum : ℝ) / volDen * avg) * Q = ((volNum : ℝ) / volDen) * (Q * avg) by ring]
      rw [show ((↑p - (↑n + ↑err)) * ↑volNum) / (↑scale * ↑volDen) =
          ((volNum : ℝ) / volDen) * (((p : ℝ) - (n + err)) / scale) by ring]
      exact mul_le_mul_of_nonneg_left hmlo hvol
    · have hzero : p - (n + err) = 0 := by omega
      simpa [hzero, hm] using mul_nonneg hvol havg
  · have hs : n ≤ p + err := by
      have hp : (0 : ℝ) ≤ (Q : ℝ) * avg := by positivity
      have hnonneg := hp.trans hmhi
      rw [le_div_iff₀ hS, zero_mul, sub_nonneg] at hnonneg
      exact_mod_cast hnonneg
    rw [le_div_iff₀ hQ']
    have hCeil := le_ceilDiv (a := (p + err - n) * volNum) hD
    change _ ≤ (upDiv ((p + err - n) * volNum) (scale * volDen) : ℝ) at hCeil
    apply le_trans _ hCeil
    simp only [Nat.cast_mul, Nat.cast_sub hs, Nat.cast_add]
    rw [hm, show ((volNum : ℝ) / volDen * avg) * Q = ((volNum : ℝ) / volDen) * (Q * avg) by ring]
    rw [show ((↑p + ↑err - ↑n) * ↑volNum) / (↑scale * ↑volDen) =
        ((volNum : ℝ) / volDen) * (((p : ℝ) + err - n) / scale) by ring]
    exact mul_le_mul_of_nonneg_left hmhi hvol

/-- The signed arithmetic in `bounds` is sound once the node sum and the
analytic error are expressed over the same positive denominator. -/
theorem MassInput.bounds_of_scaled_error {T : MassInput} {rule : MassRule} {r lo hi : ℕ}
    (hcheck : T.check rule r lo hi = true) (hden : 0 < rule.weightDen) (hV : 0 < T.volumeDen)
    (hmid : 0 < T.midpoints.prod) {avg mass : ℝ} (havg : 0 ≤ avg)
    (hm : mass = (T.volumeNum : ℝ) / T.volumeDen * avg)
    (herr : let q := T.ratios
      let gap := (r + 1) * ratioUnit - (r + T.columns.length) * q.max?.getD 0
      let factor := ratioUnit ^ r * gap * T.midpoints.prod
      let errNum := (rule.weightDen + rule.variation) * (geomCoeff q r * ratioUnit * (r + 1)) *
        (2 * T.unitDen) ^ T.columns.length * massUnit + rule.variation * factor
      let (pos, neg) := T.quadrature rule
      |(massUnit : ℝ) * avg - (((pos * factor : ℕ) : ℝ) - (neg * factor : ℕ)) /
        (rule.weightDen * factor : ℕ)| ≤ (errNum : ℝ) / (rule.weightDen * factor : ℕ)) :
    (lo : ℝ) / massUnit ≤ mass ∧ mass ≤ (hi : ℝ) / massUnit := by
  let q := T.ratios
  let gap := (r + 1) * ratioUnit - (r + T.columns.length) * q.max?.getD 0
  let factor := ratioUnit ^ r * gap * T.midpoints.prod
  let errNum := (rule.weightDen + rule.variation) * (geomCoeff q r * ratioUnit * (r + 1)) *
      (2 * T.unitDen) ^ T.columns.length * massUnit + rule.variation * factor
  have he : T.bounds rule r = some (lo, hi) := by simpa [MassInput.check] using hcheck
  cases hq : T.quadrature rule with
  | mk p n =>
    have hBounds : T.bounds rule r = if gap = 0 then none else some
      ((p * factor - (n * factor + errNum)) * T.volumeNum / (rule.weightDen * factor * T.volumeDen),
        upDiv ((p * factor + errNum - n * factor) * T.volumeNum) (rule.weightDen * factor * T.volumeDen)) := by
      simp only [MassInput.bounds, q, gap, factor, errNum, hq]
    by_cases hgap : gap = 0
    · simp [hBounds, hgap] at he
    · have hpositive : 0 < rule.weightDen * factor := by
        have hg : 0 < gap := Nat.pos_of_ne_zero hgap
        dsimp [factor]
        positivity
      simp only [hBounds, if_neg hgap, Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
      apply mass_round_sound hpositive hV (by positivity) havg hm
      simpa only [hq] using herr

end Goldbach.DS6.Finite
