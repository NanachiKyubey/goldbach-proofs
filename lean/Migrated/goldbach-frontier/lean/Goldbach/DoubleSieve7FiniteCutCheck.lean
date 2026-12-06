import Goldbach.DoubleSieve6ChambersChunks

/-! Sum each listed subset before checking its group walls. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

private def wallCheckNat (vertex vDen center cDen wall : ℕ) : Bool :=
  if center < wall * cDen then decide (vertex ≤ wall * vDen) else decide (wall * vDen ≤ vertex)

private def pointChamberCheck {k : ℕ} (p center : Point k) (g : DS6.Grid) : Bool :=
  (List.finRange k).all (fun i => (g.shortLimit :: g.primeKnots).all
    (wallCheckNat (p.num i) p.den (center.num i) center.den)) &&
  (DS5Score.groups k).all (fun s => g.groupKnots.all
    (wallCheckNat (s.map p.num).sum p.den (s.map center.num).sum center.den))

private theorem pointChamberCheck_eq {k : ℕ} (p center : Point k) (g : DS6.Grid) :
    pointChamberCheck p center g = p.chamberCheck center g := by
  unfold pointChamberCheck Point.chamberCheck
  congr 1
  · apply congrArg ((List.finRange k).all)
    funext i
    apply congrArg ((g.shortLimit :: g.primeKnots).all)
    funext b
    simp only [wallCheckNat, Point.wallCheck, Point.below, Finset.sum_singleton, decide_eq_true_eq]
  · have h (s : List (Fin k)) (hs : s ∈ DS5Score.groups k) :
        g.groupKnots.all (wallCheckNat (s.map p.num).sum p.den (s.map center.num).sum center.den) =
          g.groupKnots.all (fun b => p.wallCheck s.toFinset b (center.below s.toFinset b)) := by
      apply congrArg g.groupKnots.all
      funext b
      simp only [wallCheckNat, Point.wallCheck, Point.below, decide_eq_true_eq,
        List.sum_toFinset p.num (DS5Score.group_nodup hs), List.sum_toFinset center.num (DS5Score.group_nodup hs)]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro H
      exact List.all_eq_true.mpr fun s hs => (h s hs).symm.trans (List.all_eq_true.mp H s hs)
    · intro H
      exact List.all_eq_true.mpr fun s hs => (h s hs).trans (List.all_eq_true.mp H s hs)

def fastVertexTest {n : ℕ} (C : ChamberPacket n) (g : DS6.Grid) (p : Point (n+1)) : Bool :=
  p.sortedCheck g && pointChamberCheck p C.geometry.sample g

theorem fastVertexTest_eq {n : ℕ} (C : ChamberPacket n) (g : DS6.Grid) :
    fastVertexTest C g = C.vertexTest g := by
  funext v
  simp only [fastVertexTest, ChamberPacket.vertexTest, pointChamberCheck_eq]

def fastPacketCheck {n : ℕ} (C : ChamberPacket n) (g : DS6.Grid) (orders : List ℕ) : Bool :=
  (C.geometry.vertices.all (fastVertexTest C g) &&
    C.geometry.faces.all (fun f => (List.finRange (n+1)).all fun j => decide (f j < C.geometry.vertices.length))) &&
    C.geometry.planes.all (·.check C.geometry) && C.geometry.coverCheck C.groupIndex &&
    decide (C.masses.length = C.geometry.faces.length) &&
    decide (C.signature = C.geometry.sample.signatureNumber g) &&
    (List.finRange C.masses.length).all (C.massTest g orders)

theorem fastPacketCheck_eq {n : ℕ} (C : ChamberPacket n) (g : DS6.Grid) (orders : List ℕ) :
    fastPacketCheck C g orders = C.check g orders := by
  simp only [fastPacketCheck, fastVertexTest_eq]
  rfl

end Goldbach.DS7.Finite
