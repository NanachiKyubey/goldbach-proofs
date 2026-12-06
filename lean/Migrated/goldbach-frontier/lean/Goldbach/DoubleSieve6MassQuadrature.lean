import Goldbach.DoubleSieve6MassNodes

/-! Relate the staged natural-number quadrature to the signed real cubature. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

theorem MassRule.sum_nodes (rule : MassRule) (f : MassNode → ℝ) :
    (∑ j : Fin rule.nodes.length, f rule.nodes[j.val]) = (rule.blocks.map fun b =>
      (b.nodes.map fun ns => f ⟨ns, b.nodeDen, b.weightPos, b.weightNeg⟩).sum).sum := by
  calc
    _ = (List.ofFn (fun j : Fin rule.nodes.length => f rule.nodes[j.val])).sum := List.sum_ofFn.symm
    _ = (rule.nodes.map f).sum := by
      have he := List.map_ofFn (f := fun j : Fin rule.nodes.length => rule.nodes[j.val]) (g := f)
      rw [List.ofFn_getElem] at he
      exact congrArg List.sum he.symm
    _ = _ := by simp [MassRule.nodes, List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def]

private theorem listSum_const (xs : List (List ℕ)) (a : ℝ) : (xs.map fun _ => a).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.cast_succ, add_mul, add_comm]

/-- The bound also holds for noncanonical two-lane signed weights. -/
theorem MassRule.variation_le (rule : MassRule) (k : ℕ) (hd : 0 < rule.weightDen) :
    (rule.cubature k).variation ≤ (rule.variation : ℝ) / rule.weightDen := by
  have hD : (0 : ℝ) < rule.weightDen := by exact_mod_cast hd
  simp only [Cubature.variation, MassRule.cubature]
  rw [rule.sum_nodes (fun node => |node.weight rule.weightDen|)]
  have he (b : MassBlock) : (b.nodes.map fun ns => |(MassNode.mk ns b.nodeDen b.weightPos b.weightNeg).weight rule.weightDen|).sum =
      (b.nodes.length : ℝ) * |((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen| :=
    by simpa only [MassNode.weight] using listSum_const b.nodes |((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen|
  simp_rw [he]
  simp only [MassRule.variation, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_add,
    div_eq_mul_inv, sum_list_mul]
  have hBound (b : MassBlock) :
      (b.nodes.length : ℝ) * |((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen| ≤
      (b.nodes.length : ℝ) * ((b.weightPos : ℝ) + b.weightNeg) * (rule.weightDen : ℝ)⁻¹ := by
    rw [abs_div, abs_of_pos hD, div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) b.weightNeg],
      by linarith [Nat.cast_nonneg (α := ℝ) b.weightPos]⟩
  induction rule.blocks with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hBound b) ih

private theorem nodeSum_eq (T : MassInput) (b : MassBlock) :
    T.nodeSum b = (b.nodes.map fun ns => T.nodeFloor b.nodeDen ns).sum := by
  have he (nodes : List (List ℕ)) (acc : ℕ) :
      nodes.foldl (fun a ns => a + T.nodeFloor b.nodeDen ns) acc =
        acc + (nodes.map fun ns => T.nodeFloor b.nodeDen ns).sum := by
    induction nodes generalizing acc with
    | nil => simp
    | cons ns rest ih => simp [ih, Nat.add_assoc]
  exact (he b.nodes 0).trans (Nat.zero_add _)

private theorem quadrature_eq (T : MassInput) (rule : MassRule) :
    T.quadrature rule = ((rule.blocks.map fun b => b.weightPos * T.nodeSum b).sum,
      (rule.blocks.map fun b => b.weightNeg * T.nodeSum b).sum) := by
  have he (bs : List MassBlock) (acc : ℕ × ℕ) :
      bs.foldl (fun (p, n) b => (p + b.weightPos * T.nodeSum b, n + b.weightNeg * T.nodeSum b)) acc =
        (acc.1 + (bs.map fun b => b.weightPos * T.nodeSum b).sum,
          acc.2 + (bs.map fun b => b.weightNeg * T.nodeSum b).sum) := by
    induction bs generalizing acc with
    | nil => simp
    | cons b bs ih => cases acc; simp [ih, Nat.add_assoc]
  simp [MassInput.quadrature, he]

/-- The separate lanes of the staged computation encode the signed sum of
rounded nodes over the common weight denominator. -/
theorem MassInput.quadrature_cast (T : MassInput) (rule : MassRule) :
    (∑ j : Fin rule.nodes.length, rule.nodes[j.val].weight rule.weightDen *
      T.nodeFloor rule.nodes[j.val].den rule.nodes[j.val].numerators) =
      (((T.quadrature rule).1 : ℝ) - (T.quadrature rule).2) / rule.weightDen := by
  rw [rule.sum_nodes (fun node => node.weight rule.weightDen * T.nodeFloor node.den node.numerators)]
  rw [quadrature_eq]
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, MassNode.weight, div_eq_mul_inv]
  rw [sub_mul, sum_list_mul, sum_list_mul, ← sum_list_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [nodeSum_eq]
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [← mul_sum_list]
  ring

/-- Reduction of the scaled mass error to the analytic error and the node
rounding bound. -/
theorem MassInput.scaled_quadrature_error {T : MassInput} {rule : MassRule} {n : ℕ}
    (hT : T.WellShaped (n+1)) (hd : 0 < rule.weightDen)
    (hnode : ∀ node ∈ rule.nodes, node.numerators.length = n+1 ∧ 0 < nodeProduct node.numerators T.columns)
    {E : ℝ} (hE : 0 ≤ E)
    (happrox : |barycentricMean (baryDensity (T.vertices (k := n+1))) -
      (rule.cubature (n+1)).eval (baryDensity T.vertices)| ≤ (1 + (rule.cubature (n+1)).variation) * E) :
    |(massUnit : ℝ) * barycentricMean (baryDensity (T.vertices (k := n+1))) -
      (((T.quadrature rule).1 : ℝ) - (T.quadrature rule).2) / rule.weightDen| ≤
        (massUnit : ℝ) * ((1 + (rule.variation : ℝ) / rule.weightDen) * E) + (rule.variation : ℝ) / rule.weightDen := by
  let R := rule.cubature (n+1)
  let f := baryDensity (T.vertices (k := n+1))
  let q (j : Fin rule.nodes.length) := T.nodeFloor rule.nodes[j.val].den rule.nodes[j.val].numerators
  have hround : |(massUnit : ℝ) * R.eval f - (((T.quadrature rule).1 : ℝ) - (T.quadrature rule).2) /
      rule.weightDen| ≤ R.variation := by
    have h := R.rounding f q (Q := (massUnit : ℝ)) (fun j => by
      have hs := hnode rule.nodes[j.val] (List.getElem_mem _)
      exact T.nodeFloor_sound hT _ hs.1 hs.2)
    change |(massUnit : ℝ) * R.eval f - (∑ j : Fin rule.nodes.length, rule.nodes[j.val].weight rule.weightDen *
      T.nodeFloor rule.nodes[j.val].den rule.nodes[j.val].numerators)| ≤ R.variation at h
    rwa [T.quadrature_cast] at h
  have hv := rule.variation_le (n+1) hd
  let total := (((T.quadrature rule).1 : ℝ) - (T.quadrature rule).2) / rule.weightDen
  change |(massUnit : ℝ) * barycentricMean f - total| ≤ _
  have hmul : |(massUnit : ℝ) * (barycentricMean f - R.eval f)| ≤
      (massUnit : ℝ) * ((1 + (rule.variation : ℝ) / rule.weightDen) * E) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (massUnit : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact happrox.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hv) hE)
  rw [show (massUnit : ℝ) * barycentricMean f - total =
      (massUnit : ℝ) * (barycentricMean f - R.eval f) + ((massUnit : ℝ) * R.eval f - total) by ring]
  exact (abs_add_le _ _).trans (add_le_add hmul (hround.trans hv))

end
end Goldbach.DS6.Finite
