import Goldbach.DoubleSieve6MassMoments
import Goldbach.DoubleSieve6MassSeries
import Mathlib.Topology.Algebra.MvPolynomial

/-! The reciprocal density is approximated by a polynomial of the checked
cubature order, uniformly over the whole simplex and its nodes. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

noncomputable section

def affineCoord {k : ℕ} (v : Fin k → Fin k → ℝ) (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, w j * v j i

def coordDeviation {k : ℕ} (v : Fin k → Fin k → ℝ) (mid w : Fin k → ℝ) (i : Fin k) : ℝ :=
  1 - affineCoord v w i / mid i

def baryDensity {k : ℕ} (v : Fin k → Fin k → ℝ) (w : Fin k → ℝ) : ℝ :=
  (∏ i, affineCoord v w i)⁻¹

private def deviationPoly {k : ℕ} (v : Fin k → Fin k → ℝ) (mid : Fin k → ℝ) (i : Fin k) :
    MvPolynomial (Fin k) ℝ := 1 - ∑ j, MvPolynomial.C (v j i / mid i) * MvPolynomial.X j

def reciprocalPoly {k : ℕ} (v : Fin k → Fin k → ℝ) (mid : Fin k → ℝ) (r : ℕ) :
    MvPolynomial (Fin k) ℝ := MvPolynomial.C ((∏ i, mid i)⁻¹) *
      ∑ m ∈ range r, ∑ e ∈ Nat.antidiagonalTuple k m, ∏ j, deviationPoly v mid j ^ e j

private theorem deviationPoly_degree {k : ℕ} (v : Fin k → Fin k → ℝ) (mid : Fin k → ℝ) (i : Fin k) :
    (deviationPoly v mid i).totalDegree ≤ 1 := by
  unfold deviationPoly
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem reciprocalPoly_degree {k : ℕ} (v : Fin k → Fin k → ℝ) (mid : Fin k → ℝ) (r : ℕ) :
    (reciprocalPoly v mid r).totalDegree ≤ r - 1 := by
  unfold reciprocalPoly
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  have hh (j : Fin k) : (deviationPoly v mid j ^ e j).totalDegree ≤ e j := by
    exact (MvPolynomial.totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left (e j) (deviationPoly_degree v mid j))
  exact (sum_le_sum fun j _ => hh j).trans (by rw [Nat.mem_antidiagonalTuple.mp he]; exact Nat.le_pred_of_lt (mem_range.mp hm))

private theorem deviationPoly_eval {k : ℕ} (v : Fin k → Fin k → ℝ) (mid w : Fin k → ℝ) (i : Fin k) :
    MvPolynomial.eval w (deviationPoly v mid i) = coordDeviation v mid w i := by
  simp only [deviationPoly, map_sub, map_one, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    coordDeviation, affineCoord, sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem reciprocalPoly_eval {k : ℕ} (v : Fin k → Fin k → ℝ) (mid w : Fin k → ℝ) (r : ℕ) :
    MvPolynomial.eval w (reciprocalPoly v mid r) =
      (∏ i, mid i)⁻¹ * ∑ m ∈ range r, homogeneous (coordDeviation v mid w) m := by
  simp [reciprocalPoly, homogeneous, deviationPoly_eval]

private theorem coordDeviation_bound {k : ℕ} (v : Fin k → Fin k → ℝ) (mid q w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hv : ∀ j i, |1 - v j i / mid i| ≤ q i) (i : Fin k) :
    |coordDeviation v mid w i| ≤ q i := by
  have he : coordDeviation v mid w i = ∑ j, w j * (1 - v j i / mid i) := by
    simp only [coordDeviation, affineCoord, mul_sub, mul_one, sum_sub_distrib, hs, sum_div]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    _ ≤ ∑ j, |w j * (1 - v j i / mid i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * q i := sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hv j i) (hw j)
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- The Taylor error after scaling by the reciprocal of the product of the
centers. This applies to every barycentric point with nonnegative weights. -/
theorem reciprocalPoly_error {k r : ℕ} (hk : 1 ≤ k) (v : Fin k → Fin k → ℝ)
    (mid q w : Fin k → ℝ) {qMax : ℝ} (hmid : ∀ i, 0 < mid i)
    (hw : ∀ j, 0 ≤ w j) (hws : ∑ j, w j = 1)
    (hv : ∀ j i, |1 - v j i / mid i| ≤ q i) (hq : ∀ i, q i ≤ qMax)
    (hmax : 0 ≤ qMax) (hq1 : qMax < 1) (hgap : ((r : ℝ) + k) * qMax / (r + 1) < 1) :
    |baryDensity v w - MvPolynomial.eval w (reciprocalPoly v mid r)| ≤
      (∏ i, mid i)⁻¹ * (homogeneous q r / (1 - ((r : ℝ) + k) * qMax / (r + 1))) := by
  have hprod : 0 < ∏ i, mid i := prod_pos fun i _ => hmid i
  have he : baryDensity v w = (∏ i, mid i)⁻¹ * (∏ i, (1 - coordDeviation v mid w i)⁻¹) := by
    simp_rw [baryDensity, coordDeviation, sub_sub_cancel, inv_div, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib]
    rw [inv_mul_cancel_left₀ hprod.ne']
  rw [he, reciprocalPoly_eval, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hprod.le)]
  exact mul_le_mul_of_nonneg_left
    (reciprocal_tail hk (fun i => ⟨coordDeviation_bound v mid q w hw hws hv i, hq i⟩) hmax hq1 hgap)
    (by positivity)

private theorem fill_inside {n : ℕ} (x : Fin n → ℝ) (hx : x ∈ positiveSimplex n 1) :
    (∀ i, 0 ≤ fillSimplex 1 x i) ∧ (∑ i, fillSimplex 1 x i) = 1 := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [fillSimplex] using sub_nonneg.mpr hx.2
    · simpa [fillSimplex] using hx.1 j
  · rw [Fin.sum_univ_castSucc]
    simp [fillSimplex]

private theorem continuous_fill {n : ℕ} : Continuous (fillSimplex (n := n) (1 : ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases (motive := fun i => Continuous (fun x : Fin n → ℝ => fillSimplex 1 x i)) ?_ (fun i => ?_) i
  · simp only [fillSimplex, Fin.lastCases_last]
    fun_prop
  · simp only [fillSimplex, Fin.lastCases_castSucc]
    fun_prop

/-- Uniform remainder for the full signed cubature. Positivity of vertex
coordinates supplies integrability of the reciprocal density. -/
theorem Cubature.reciprocal_error {n m r : ℕ} {R : Cubature (n + 1) m} (hR : R.Exact (r - 1))
    (v : Fin (n + 1) → Fin (n + 1) → ℝ) (mid q : Fin (n + 1) → ℝ) {qMax : ℝ}
    (hv₀ : ∀ j i, 0 < v j i) (hmid : ∀ i, 0 < mid i)
    (hnode : ∀ j, (∀ i, 0 ≤ R.node j i) ∧ (∑ i, R.node j i) = 1)
    (hv : ∀ j i, |1 - v j i / mid i| ≤ q i) (hq : ∀ i, q i ≤ qMax)
    (hmax : 0 ≤ qMax) (hq1 : qMax < 1) (hgap : ((r : ℝ) + (n + 1 : ℕ)) * qMax / (r + 1) < 1) :
    |barycentricMean (baryDensity v) - R.eval (baryDensity v)| ≤
      (1 + R.variation) * ((∏ i, mid i)⁻¹ *
        (homogeneous q r / (1 - ((r : ℝ) + (n + 1 : ℕ)) * qMax / (r + 1)))) := by
  have hc (i : Fin (n + 1)) : Continuous (fun x : Fin n → ℝ => affineCoord v (fillSimplex 1 x) i) := by
    unfold affineCoord
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fill).mul continuous_const
  have hcont : Continuous (fun x : Fin n → ℝ => ∏ i, affineCoord v (fillSimplex 1 x) i) :=
    continuous_finsetProd _ fun i _ => hc i
  have hpos (x : Fin n → ℝ) (hx : x ∈ positiveSimplex n 1) (i : Fin (n + 1)) :
      0 < affineCoord v (fillSimplex 1 x) i := by
    obtain ⟨hw, hs⟩ := fill_inside x hx
    have hx' : ∃ j, 0 < fillSimplex 1 x j := by
      by_contra! h
      have hzero : ∀ j, fillSimplex 1 x j = 0 := fun j => le_antisymm (h j) (hw j)
      simp [hzero] at hs
    obtain ⟨j, hj⟩ := hx'
    exact sum_pos' (fun l _ => mul_nonneg (hw l) (hv₀ l i).le)
      ⟨j, mem_univ _, mul_pos hj (hv₀ _ _)⟩
  have hf : IntegrableOn (fun x : Fin n → ℝ => baryDensity v (fillSimplex 1 x)) (positiveSimplex n 1) :=
    (hcont.continuousOn.inv₀ (fun x hx => (prod_pos fun i _ => hpos x hx i).ne')).integrableOn_compact
      (isCompact_positiveSimplex _ _)
  have hp := ((MvPolynomial.continuous_eval (p := reciprocalPoly v mid r)).comp continuous_fill).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_positiveSimplex n 1)
  apply R.error_of_approximation hR _ _ (reciprocalPoly_degree _ _ _) hf hp
  · intro x hx
    exact reciprocalPoly_error (by omega) v mid q _ hmid (fill_inside x hx).1 (fill_inside x hx).2 hv hq hmax hq1 hgap
  · intro j
    exact reciprocalPoly_error (by omega) v mid q _ hmid (hnode j).1 (hnode j).2 hv hq hmax hq1 hgap

end
end Goldbach.DS6.Finite
