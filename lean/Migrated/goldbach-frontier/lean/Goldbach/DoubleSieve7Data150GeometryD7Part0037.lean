import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0037Packet : ChamberPacket 6 :=
  ⟨⟨⟨![21761, 21965, 22186, 22475, 23733, 24243, 25637], 45⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 9, 2, 7, 5, 6], ![0, 1, 9, 2, 7, 8, 6], ![0, 1, 9, 10, 2, 8, 6], ![0, 11, 9, 2, 7, 5, 6], ![0, 11, 9, 2, 7, 8, 6], ![0, 11, 9, 10, 2, 8, 6], ![0, 11, 12, 10, 2, 8, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨7, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087726596238453861936553058570532131503650281579106113107757475654122403979591065819676672⟩

theorem w150D7Packet0037_misc : w150D7Packet0037Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D7Packet0037_vertices01 : sliceAll w150D7Packet0037Packet.geometry.vertices (fastVertexTest w150D7Packet0037Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D7Packet0037_vertices02 : sliceAll w150D7Packet0037Packet.geometry.vertices (fastVertexTest w150D7Packet0037Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D7Packet0037_vertices03 : sliceAll w150D7Packet0037Packet.geometry.vertices (fastVertexTest w150D7Packet0037Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D7Packet0037_vertices04 : sliceAll w150D7Packet0037Packet.geometry.vertices (fastVertexTest w150D7Packet0037Packet witness150Geometry) 12 1 = true := by
  decide +kernel

theorem w150D7Packet0037_vertices_all : sliceLedger w150D7Packet0037Packet.geometry.vertices (fastVertexTest w150D7Packet0037Packet witness150Geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0037_vertices01, w150D7Packet0037_vertices02, w150D7Packet0037_vertices03, w150D7Packet0037_vertices04] <;> decide

theorem w150D7Packet0037_vertices_all_standard : sliceLedger w150D7Packet0037Packet.geometry.vertices (w150D7Packet0037Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0037_vertices_all

theorem w150D7Packet0037_planes01 : sliceAll w150D7Packet0037Packet.geometry.planes (fun G => G.check w150D7Packet0037Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0037_planes02 : sliceAll w150D7Packet0037Packet.geometry.planes (fun G => G.check w150D7Packet0037Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D7Packet0037_planes_all : sliceLedger w150D7Packet0037Packet.geometry.planes (fun G => G.check w150D7Packet0037Packet.geometry) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0037_planes01, w150D7Packet0037_planes02] <;> decide

theorem w150D7Packet0037_pairs01 : sliceAll (List.range w150D7Packet0037Packet.geometry.faces.length) w150D7Packet0037Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D7Packet0037_pairs02 : sliceAll (List.range w150D7Packet0037Packet.geometry.faces.length) w150D7Packet0037Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D7Packet0037_pairs03 : sliceAll (List.range w150D7Packet0037Packet.geometry.faces.length) w150D7Packet0037Packet.pairTests 8 2 = true := by
  decide +kernel

theorem w150D7Packet0037_pairs_all : sliceLedger (List.range w150D7Packet0037Packet.geometry.faces.length) w150D7Packet0037Packet.pairTests 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0037_pairs01, w150D7Packet0037_pairs02, w150D7Packet0037_pairs03] <;> decide

theorem w150D7Packet0037_volumes01 : sliceAll (List.finRange w150D7Packet0037Packet.masses.length) (w150D7Packet0037Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0037_volumes02 : sliceAll (List.finRange w150D7Packet0037Packet.masses.length) (w150D7Packet0037Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D7Packet0037_volumes03 : sliceAll (List.finRange w150D7Packet0037Packet.masses.length) (w150D7Packet0037Packet.massTest witness150Geometry [3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D7Packet0037_volumes04 : sliceAll (List.finRange w150D7Packet0037Packet.masses.length) (w150D7Packet0037Packet.massTest witness150Geometry [3, 4, 5]) 9 1 = true := by
  decide +kernel

theorem w150D7Packet0037_volumes_all : sliceLedger (List.finRange w150D7Packet0037Packet.masses.length) (w150D7Packet0037Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0037_volumes01, w150D7Packet0037_volumes02, w150D7Packet0037_volumes03, w150D7Packet0037_volumes04] <;> decide

def w150D7Packet0037 : List (ChamberPacket 6) := [w150D7Packet0037Packet]

theorem w150D7Packet0037_checked : w150D7Packet0037.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0037_misc w150D7Packet0037_vertices_all_standard w150D7Packet0037_planes_all w150D7Packet0037_pairs_all w150D7Packet0037_volumes_all, rfl⟩

theorem w150D7Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0037) 431982454579200000000000000000 558388866218400 = true := by decide +kernel


end Goldbach.DS7.Finite
