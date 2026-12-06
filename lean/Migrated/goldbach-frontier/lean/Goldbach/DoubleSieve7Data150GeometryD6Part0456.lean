import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part130
import Goldbach.DoubleSieve7Data150MassD6Part131
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0456Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10213, 10657, 10935, 11491, 15972, 19932], 22⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![456, 456, 456, 644, 676, 912], 1⟩, ⟨![503, 503, 503, 503, 676, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩, ⟨![1368, 1556, 1556, 1556, 2028, 2736], 3⟩, ⟨![456, 456, 550, 550, 676, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 7, 3], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 7, 3], ![0, 13, 14, 15, 7, 3], ![0, 13, 14, 15, 10, 3], ![0, 13, 14, 10, 3, 5], ![0, 13, 14, 10, 12, 5]], [
      ⟨⟨![⟨0, 165⟩, ⟨55, 0⟩, ⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 110⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨0, 73956⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨152556, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨134400, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 15720⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [6, 12], [7, 13]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨50, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨128928, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨209, 0⟩, ⟨121, 0⟩, ⟨165, 0⟩, ⟨183, 0⟩], ⟨457668, 0⟩⟩, [11, 18], [12, 13, 19]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 35784⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨128928, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨33, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11], [8, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [4, 12, 12, 2, 2], [12, 12, 2, 2], [2, 13, 13], [13, 13], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158316930638613941823137789752310173989336907252877452181199881460948792758833397104640⟩

theorem w150D6Packet0456_misc : w150D6Packet0456Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0456_vertices01 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0456_vertices02 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0456_vertices03 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0456_vertices04 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0456_vertices_all : sliceLedger w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_vertices01, w150D6Packet0456_vertices02, w150D6Packet0456_vertices03, w150D6Packet0456_vertices04] <;> decide

theorem w150D6Packet0456_vertices_all_standard : sliceLedger w150D6Packet0456Packet.geometry.vertices (w150D6Packet0456Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0456_vertices_all

theorem w150D6Packet0456_planes01 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0456_planes02 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0456_planes03 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0456_planes04 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0456_planes05 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 12 2 = true := by
  decide +kernel

theorem w150D6Packet0456_planes_all : sliceLedger w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_planes01, w150D6Packet0456_planes02, w150D6Packet0456_planes03, w150D6Packet0456_planes04, w150D6Packet0456_planes05] <;> decide

theorem w150D6Packet0456_pairs01 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0456_pairs02 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0456_pairs03 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0456_pairs04 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0456_pairs05 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0456_pairs_all : sliceLedger (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_pairs01, w150D6Packet0456_pairs02, w150D6Packet0456_pairs03, w150D6Packet0456_pairs04, w150D6Packet0456_pairs05] <;> decide

theorem w150D6Packet0456_volumes01 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes02 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes03 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes04 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes05 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes06 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes07 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0456_volumes_all : sliceLedger (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_volumes01, w150D6Packet0456_volumes02, w150D6Packet0456_volumes03, w150D6Packet0456_volumes04, w150D6Packet0456_volumes05, w150D6Packet0456_volumes06, w150D6Packet0456_volumes07] <;> decide

def w150D6Packet0456 : List (ChamberPacket 5) := [w150D6Packet0456Packet]

theorem w150D6Packet0456_checked : w150D6Packet0456.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0456_misc w150D6Packet0456_vertices_all_standard w150D6Packet0456_planes_all w150D6Packet0456_pairs_all w150D6Packet0456_volumes_all, rfl⟩

theorem w150D6Packet0456_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0456) 32651735040000000000000 1539993510000 = true := by decide +kernel


end Goldbach.DS7.Finite
