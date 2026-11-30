import GBLinnikShortGateFreeDir10Weight1
import GBLinnikShortGateFreeDir10Weight2
import GBLinnikShortGateFreeDir10Weight3
import GBLinnikShortGateFreeDir10Scalar

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikGateFree GBLinnikTransfer
namespace GBLinnikShortDirection
open GBLinnikPureDir7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem phase10 : ∀ k : Fin 15, coeffs (37/5) (67+k.val) =
    List.ofFn (fun j : Fin (71+k.val) => (37/5:ℚ)*wfQ (71+k.val) (j.val+1)) := by decide +kernel

theorem moment10 (k : Fin 15) :
    GBLinnikGateFree.moment (-7/25) (24/25) (37/5) (67+k.val) ≤ (shortM10 k.val:ℝ) :=
  moment_from_shortCache (B:=9) (p:=-7/25) (q:=24/25) (t:=37/5)
    (v₁:=d10W1) (v₂:=d10W2) (v₃:=d10W3) (U:=shortM10 k.val) (n:=67+k.val)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    d10W1_computed d10W2_computed d10W3_computed (rawBatchCheck_sound raw10 k.isLt)

theorem actual10 (N : ℕ) (i : Fin 40) (hN : slab N = shortL i)
    (j : ℕ) (hj : j<(certifiedAt (shortIndex i)).layers.size) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt (shortIndex i)).layers[j]! d10)).toReal ≤
      ((certifiedAt (shortIndex i)).eps[j]!:ℝ)*probabilityWeight d10 := by
  let k : Fin 24 := ⟨j, (shortGeometry i).2.2 ▸ hj⟩
  have ha (r : Layer) : (r.hs d10).real.a = ((-7/25:ℚ):ℝ) := by
    norm_num [d10,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals]
  have hb (r : Layer) : (r.hs d10).real.b = ((24/25:ℚ):ℝ) := by
    norm_num [d10,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals]
  exact actual_short (dir:=d10) (t:=37/5) (u:=-7/25) (v:=24/25) (U:=shortM10) (p:=pack10)
    (by norm_num) prob10 phase10 moment10 packetRows10 packetBounds10 ha hb N i hN k A M

end GBLinnikShortDirection


namespace GBLinnikShortDirection
open GBLinnikPolygon.Batch GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
open GBLinnikSlabs Set MeasureTheory
theorem actual10_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N ≤ 85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d10)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d10 := by
  let a := archiveIndex c hc.1
  have hL : (manuscriptTable[a.val]!).cell.L = slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have ha : a.val < 40 := (short_archive_class a).mp (by rw [hL]; exact hK)
  let i : Fin 40 := ⟨a.val,ha⟩
  have hi : shortIndex i = a := Fin.ext rfl
  have hN : slab N = shortL i := by unfold shortL; rw [hi]; exact hL.symm
  have hj' : j < (certifiedAt (shortIndex i)).layers.size := by rw [hi]; exact hj
  have hh := actual10 N i hN j hj' A M
  rw [hi] at hh
  exact hh

end GBLinnikShortDirection
