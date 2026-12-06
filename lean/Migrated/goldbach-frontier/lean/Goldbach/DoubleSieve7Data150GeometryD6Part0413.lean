import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part121
import Goldbach.DoubleSieve7Data150MassD6Part122
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0413Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9856, 9904, 11104, 12496, 13552, 15088], 20⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 7, 6], ![0, 1, 2, 4, 8, 9], ![0, 1, 2, 4, 5, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 2, 10, 9, 11], ![0, 1, 2, 5, 9, 11], ![0, 1, 2, 5, 7, 11], ![0, 1, 2, 3, 4, 8], ![0, 1, 2, 3, 12, 8], ![0, 1, 2, 10, 12, 8], ![0, 13, 14, 5, 7, 6], ![0, 13, 1, 5, 7, 6], ![0, 13, 1, 5, 9, 11], ![0, 13, 1, 5, 7, 11], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 3, 5, 6], ![0, 15, 2, 5, 7, 6], ![0, 15, 14, 5, 7, 6]], [
      ⟨⟨![⟨118, 0⟩, ⟨0, 223⟩, ⟨12, 0⟩, ⟨0, 141⟩, ⟨0, 141⟩], ⟨0, 229464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 86⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨0, 94⟩], ⟨0, 99708⟩⟩, [0, 1, 3, 4], [2, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 76488⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨53268, 0⟩⟩, [3, 4, 9, 10], [5, 6, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 1849⟩, ⟨172, 0⟩, ⟨0, 2225⟩, ⟨0, 2021⟩], ⟨0, 3502056⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1770, 0⟩, ⟨0, 3447⟩, ⟨172, 0⟩, ⟨0, 2225⟩, ⟨0, 2021⟩], ⟨0, 3502056⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨88656, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33768, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 7, 7, 1, 1, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 1, 1, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [10, 10, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [11, 8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 5, 5, 5, 5], [12, 7, 4, 4, 4, 4, 5, 5, 5, 5], [7, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 18, 19], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0727 w150MassD6Chunk0727_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100764861994757716580634634239151130493291855872⟩

theorem w150D6Packet0413_misc : w150D6Packet0413Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0413_vertices01 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0413_vertices02 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0413_vertices03 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0413_vertices04 : sliceAll w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0413_vertices_all : sliceLedger w150D6Packet0413Packet.geometry.vertices (fastVertexTest w150D6Packet0413Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_vertices01, w150D6Packet0413_vertices02, w150D6Packet0413_vertices03, w150D6Packet0413_vertices04] <;> decide

theorem w150D6Packet0413_vertices_all_standard : sliceLedger w150D6Packet0413Packet.geometry.vertices (w150D6Packet0413Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0413_vertices_all

theorem w150D6Packet0413_planes01 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes02 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes03 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes04 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes05 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes06 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0413_planes07 : sliceAll w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0413_planes_all : sliceLedger w150D6Packet0413Packet.geometry.planes (fun G => G.check w150D6Packet0413Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_planes01, w150D6Packet0413_planes02, w150D6Packet0413_planes03, w150D6Packet0413_planes04, w150D6Packet0413_planes05, w150D6Packet0413_planes06, w150D6Packet0413_planes07] <;> decide

theorem w150D6Packet0413_pairs01 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0413_pairs02 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0413_pairs03 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0413_pairs04 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0413_pairs05 : sliceAll (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0413_pairs_all : sliceLedger (List.range w150D6Packet0413Packet.geometry.faces.length) w150D6Packet0413Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_pairs01, w150D6Packet0413_pairs02, w150D6Packet0413_pairs03, w150D6Packet0413_pairs04, w150D6Packet0413_pairs05] <;> decide

theorem w150D6Packet0413_volumes01 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes02 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes03 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes04 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes05 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes06 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes07 : sliceAll (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0413_volumes_all : sliceLedger (List.finRange w150D6Packet0413Packet.masses.length) (w150D6Packet0413Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0413_volumes01, w150D6Packet0413_volumes02, w150D6Packet0413_volumes03, w150D6Packet0413_volumes04, w150D6Packet0413_volumes05, w150D6Packet0413_volumes06, w150D6Packet0413_volumes07] <;> decide

def w150D6Packet0413 : List (ChamberPacket 5) := [w150D6Packet0413Packet]

theorem w150D6Packet0413_checked : w150D6Packet0413.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0413_misc w150D6Packet0413_vertices_all_standard w150D6Packet0413_planes_all w150D6Packet0413_pairs_all w150D6Packet0413_volumes_all, rfl⟩

theorem w150D6Packet0413_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0413) 32651735040000000000000 17696870400 = true := by decide +kernel


end Goldbach.DS7.Finite
