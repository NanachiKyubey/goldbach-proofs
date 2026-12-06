import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part154
import Goldbach.DoubleSieve7Data150MassD6Part155
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0531Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9352, 9546, 9934, 13308, 13752, 16108], 20⟩, [⟨![456, 456, 456, 672, 676, 884], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 9, 10], ![0, 1, 12, 11, 9, 10], ![0, 13, 14, 15, 3, 6], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 7, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 1, 14, 15, 3, 6], ![0, 1, 14, 2, 3, 6], ![0, 1, 14, 2, 7, 6], ![0, 1, 8, 15, 3, 6]], [
      ⟨⟨![⟨0, 698⟩, ⟨86, 0⟩, ⟨0, 306⟩, ⟨0, 2805⟩, ⟨0, 306⟩], ⟨0, 2510424⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2805⟩, ⟨86, 0⟩, ⟨0, 306⟩, ⟨0, 2805⟩, ⟨0, 306⟩], ⟨0, 3471216⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2805, 0⟩, ⟨110, 0⟩, ⟨110, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩], ⟨3471216, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩], ⟨747432, 0⟩⟩, [0, 1, 2], [8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 93828⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 6⟩], ⟨0, 49224⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [15, 16, 17, 18]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨110, 0⟩, ⟨110, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩], ⟨2510424, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨918, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨3025, 0⟩, ⟨330, 0⟩], ⟨2707320, 0⟩⟩, [3, 4], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨41016, 0⟩⟩, [3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨918, 0⟩, ⟨0, 110⟩, ⟨110, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩], ⟨2510424, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨49224, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [9, 15], [10, 11, 16, 17]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 54084⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [10, 16], [11, 17]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨54084, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩], ⟨157272, 0⟩⟩, [15, 16, 17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [0, 6, 6, 7, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 7, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [9, 10, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [10, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [11, 11, 12, 12, 12, 13, 13, 13, 13], [14, 12, 12, 12, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13], [15, 16, 13, 13, 13, 13], [16, 13, 13, 13, 13], [13, 13, 13, 13], [11, 11, 17], [14, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0925 w150MassD6Chunk0925_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0926 w150MassD6Chunk0926_checked ⟨0, by decide⟩],
    161390602950985728260058146049066237406966814691614665313725604570956011611953192687804623992701355530270335330993307648⟩

theorem w150D6Packet0531_misc : w150D6Packet0531Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0531_vertices01 : sliceAll w150D6Packet0531Packet.geometry.vertices (fastVertexTest w150D6Packet0531Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0531_vertices02 : sliceAll w150D6Packet0531Packet.geometry.vertices (fastVertexTest w150D6Packet0531Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0531_vertices03 : sliceAll w150D6Packet0531Packet.geometry.vertices (fastVertexTest w150D6Packet0531Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0531_vertices04 : sliceAll w150D6Packet0531Packet.geometry.vertices (fastVertexTest w150D6Packet0531Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0531_vertices_all : sliceLedger w150D6Packet0531Packet.geometry.vertices (fastVertexTest w150D6Packet0531Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0531_vertices01, w150D6Packet0531_vertices02, w150D6Packet0531_vertices03, w150D6Packet0531_vertices04] <;> decide

theorem w150D6Packet0531_vertices_all_standard : sliceLedger w150D6Packet0531Packet.geometry.vertices (w150D6Packet0531Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0531_vertices_all

theorem w150D6Packet0531_planes01 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes02 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes03 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes04 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes05 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes06 : sliceAll w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0531_planes_all : sliceLedger w150D6Packet0531Packet.geometry.planes (fun G => G.check w150D6Packet0531Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0531_planes01, w150D6Packet0531_planes02, w150D6Packet0531_planes03, w150D6Packet0531_planes04, w150D6Packet0531_planes05, w150D6Packet0531_planes06] <;> decide

theorem w150D6Packet0531_pairs01 : sliceAll (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0531_pairs02 : sliceAll (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0531_pairs03 : sliceAll (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0531_pairs04 : sliceAll (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0531_pairs05 : sliceAll (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 16 3 = true := by
  decide +kernel

theorem w150D6Packet0531_pairs_all : sliceLedger (List.range w150D6Packet0531Packet.geometry.faces.length) w150D6Packet0531Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0531_pairs01, w150D6Packet0531_pairs02, w150D6Packet0531_pairs03, w150D6Packet0531_pairs04, w150D6Packet0531_pairs05] <;> decide

theorem w150D6Packet0531_volumes01 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes02 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes03 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes04 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes05 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes06 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes07 : sliceAll (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0531_volumes_all : sliceLedger (List.finRange w150D6Packet0531Packet.masses.length) (w150D6Packet0531Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0531_volumes01, w150D6Packet0531_volumes02, w150D6Packet0531_volumes03, w150D6Packet0531_volumes04, w150D6Packet0531_volumes05, w150D6Packet0531_volumes06, w150D6Packet0531_volumes07] <;> decide

def w150D6Packet0531 : List (ChamberPacket 5) := [w150D6Packet0531Packet]

theorem w150D6Packet0531_checked : w150D6Packet0531.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0531_misc w150D6Packet0531_vertices_all_standard w150D6Packet0531_planes_all w150D6Packet0531_pairs_all w150D6Packet0531_volumes_all, rfl⟩

theorem w150D6Packet0531_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0531) 32651735040000000000000 518404392000 = true := by decide +kernel


end Goldbach.DS7.Finite
