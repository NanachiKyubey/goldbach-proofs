import Goldbach.DoubleSieve6MassRule
import Goldbach.DoubleSieve6MassGeometry
import Goldbach.DoubleSieve6MassApprox
import Goldbach.DoubleSieve5ChambersAuxRound

/-! The node floors use the reciprocal density evaluated at the decoded
barycentric nodes of the checked simplex. -/

namespace Goldbach.DS6.Finite

open Finset DS5Chambers
open scoped Classical

noncomputable section

structure MassInput.WellShaped (T : MassInput) (k : ℕ) : Prop where
  unit_pos : 0 < T.unitDen
  columns : T.columns.length = k
  rows : ∀ col ∈ T.columns, col.length = k ∧ ∀ a ∈ col, 0 < a

private theorem ofFn_index {α : Type} [Inhabited α] {k : ℕ} (l : List α) (h : l.length = k) :
    List.ofFn (fun i : Fin k => l[i.val]!) = l := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.symm
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rw [getElem!_pos l i hj]

private theorem dot_ofFn {k : ℕ} (a b : Fin k → ℕ) :
    dotNat (List.ofFn a) (List.ofFn b) = ∑ j, a j * b j := by
  induction k with
  | zero => simp [dotNat]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, dotNat, Fin.sum_univ_succ, ih]

private theorem nodeProd_map (ns : List ℕ) (cs : List (List ℕ)) :
    nodeProduct ns cs = (cs.map (dotNat ns)).prod := by
  induction cs with
  | nil => rfl
  | cons col cs ih => simp [nodeProduct, ih]

private theorem nodeProd_cast {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (node : MassNode)
    (hnode : node.numerators.length = k) :
    (nodeProduct node.numerators T.columns : ℝ) =
      ∏ i : Fin k, ∑ j : Fin k, ((node.numerators[j.val]! : ℕ) : ℝ) *
        ((T.columns[i.val]!).getD j.val 0 : ℝ) := by
  have hcol (i : Fin k) : T.columns[i.val]! ∈ T.columns := by
    have hi : i.val < T.columns.length := by simpa [hT.columns] using i.isLt
    rw [getElem!_pos T.columns i.val hi]
    exact List.getElem_mem _
  conv_lhs => rw [nodeProd_map, ← ofFn_index T.columns hT.columns, List.map_ofFn, List.prod_ofFn]
  push_cast
  apply prod_congr rfl
  intro i _
  have hh : dotNat node.numerators (T.columns[i.val]!) =
      ∑ j : Fin k, node.numerators[j.val]! * (T.columns[i.val]!)[j.val]! := by
    calc
      _ = dotNat (List.ofFn (fun j : Fin k => node.numerators[j.val]!))
          (List.ofFn (fun j : Fin k => (T.columns[i.val]!)[j.val]!)) := by
        rw [ofFn_index _ hnode, ofFn_index _ (hT.rows _ (hcol i)).1]
      _ = _ := dot_ofFn _ _
  change (dotNat node.numerators (T.columns[i.val]!) : ℝ) = _
  rw [hh]
  push_cast
  apply sum_congr rfl
  intro j _
  have hj : j.val < (T.columns[i.val]!).length := by rw [(hT.rows _ (hcol i)).1]; exact j.isLt
  rw [getElem!_pos (T.columns[i.val]!) j.val hj, List.getD_eq_getElem _ _ hj]

/-- Multiplying the affine node coordinates gives exactly the natural product
in the rounding denominator. -/
theorem MassInput.nodeValue_eq {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (node : MassNode)
    (hnode : node.numerators.length = k) : baryDensity (T.vertices (k := k)) node.point =
      ((T.unitDen : ℝ) * node.den) ^ k / (nodeProduct node.numerators T.columns : ℝ) := by
  unfold baryDensity
  have he (i : Fin k) : affineCoord T.vertices node.point i =
      (∑ j : Fin k, ((node.numerators[j.val]! : ℕ) : ℝ) * ((T.columns[i.val]!).getD j.val 0 : ℝ)) /
        ((T.unitDen : ℝ) * node.den) := by
    unfold affineCoord
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    simp only [MassNode.point, MassInput.vertices]
    ring
  simp_rw [he, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← nodeProd_cast hT node hnode, inv_div]

private theorem floorDiv_add_one {num den : ℕ} (hd : 0 < den) :
    (num : ℝ) / den ≤ (num / den : ℕ) + 1 := by
  have hD : (0 : ℝ) < den := by exact_mod_cast hd
  rw [div_le_iff₀ hD]
  have h := Nat.div_add_mod num den
  have hle := (Nat.mod_lt num hd).le
  have he : num ≤ (num / den + 1) * den := calc
    num = den * (num / den) + num % den := h.symm
    _ ≤ den * (num / den) + den := Nat.add_le_add_left hle _
    _ = _ := by ring
  exact_mod_cast he

/-- Outward fractional rounding for one node, including unit scaling. -/
theorem MassInput.nodeFloor_sound {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (node : MassNode)
    (hnode : node.numerators.length = k) (hp : 0 < nodeProduct node.numerators T.columns) :
    let original := (massUnit : ℝ) * baryDensity (T.vertices (k := k)) node.point
    let rounded := T.nodeFloor node.den node.numerators
    (rounded : ℝ) ≤ original ∧ original ≤ (rounded : ℝ) + 1 := by
  simp only [T.nodeValue_eq hT node hnode, MassInput.nodeFloor, hT.columns]
  have he : (massUnit : ℝ) * (((T.unitDen : ℝ) * node.den) ^ k / ↑(nodeProduct node.numerators T.columns)) =
      (↑((T.unitDen * node.den) ^ k * massUnit) : ℝ) / ↑(nodeProduct node.numerators T.columns) := by
    push_cast
    ring
  rw [he]
  exact ⟨floorDiv_le hp, floorDiv_add_one hp⟩

end
end Goldbach.DS6.Finite
