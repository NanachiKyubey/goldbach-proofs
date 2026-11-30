import GBLinnikShortGateFreeDir11Weight1
import GBLinnikShortGateFreeDir11Weight2
import GBLinnikShortGateFreeDir11Weight3
import GBLinnikShortGateFreeDir11Scalar

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikGateFree GBLinnikTransfer
namespace GBLinnikShortDirection
open GBLinnikPureDir7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem phase11 : ∀ k : Fin 15, coeffs (15/2) (67+k.val) =
    List.ofFn (fun j : Fin (71+k.val) => (15/2:ℚ)*wfQ (71+k.val) (j.val+1)) := by decide +kernel

theorem moment11 (k : Fin 15) :
    GBLinnikGateFree.moment (-12/37) (35/37) (15/2) (67+k.val) ≤ (shortM11 k.val:ℝ) :=
  moment_from_shortCache (B:=9) (p:=-12/37) (q:=35/37) (t:=15/2)
    (v₁:=d11W1) (v₂:=d11W2) (v₃:=d11W3) (U:=shortM11 k.val) (n:=67+k.val)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    d11W1_computed d11W2_computed d11W3_computed (rawBatchCheck_sound raw11 k.isLt)

theorem actual11 (N : ℕ) (i : Fin 40) (hN : slab N = shortL i)
    (j : ℕ) (hj : j<(certifiedAt (shortIndex i)).layers.size) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt (shortIndex i)).layers[j]! d11)).toReal ≤
      ((certifiedAt (shortIndex i)).eps[j]!:ℝ)*probabilityWeight d11 := by
  let k : Fin 24 := ⟨j, (shortGeometry i).2.2 ▸ hj⟩
  have ha (r : Layer) : (r.hs d11).real.a = ((-12/37:ℚ):ℝ) := by
    norm_num [d11,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals]
  have hb (r : Layer) : (r.hs d11).real.b = ((35/37:ℚ):ℝ) := by
    norm_num [d11,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals]
  exact actual_short (dir:=d11) (t:=15/2) (u:=-12/37) (v:=35/37) (U:=shortM11) (p:=pack11)
    (by norm_num) prob11 phase11 moment11 packetRows11 packetBounds11 ha hb N i hN k A M

end GBLinnikShortDirection


namespace GBLinnikShortDirection
open GBLinnikPolygon.Batch GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
open GBLinnikSlabs Set MeasureTheory
theorem actual11_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N ≤ 85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d11)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d11 := by
  let a := archiveIndex c hc.1
  have hL : (manuscriptTable[a.val]!).cell.L = slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have ha : a.val < 40 := (short_archive_class a).mp (by rw [hL]; exact hK)
  let i : Fin 40 := ⟨a.val,ha⟩
  have hi : shortIndex i = a := Fin.ext rfl
  have hN : slab N = shortL i := by unfold shortL; rw [hi]; exact hL.symm
  have hj' : j < (certifiedAt (shortIndex i)).layers.size := by rw [hi]; exact hj
  have hh := actual11 N i hN j hj' A M
  rw [hi] at hh
  exact hh

end GBLinnikShortDirection
