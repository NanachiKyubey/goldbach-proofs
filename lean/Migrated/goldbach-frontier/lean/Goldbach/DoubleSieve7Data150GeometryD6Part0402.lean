import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part117
import Goldbach.DoubleSieve7Data150MassD6Part118
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0402Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9729, 10161, 11119, 12215, 13560, 15216], 20⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 8, 9], ![0, 1, 2, 6, 7, 9], ![0, 1, 2, 3, 4, 10], ![0, 1, 2, 6, 8, 10], ![0, 1, 2, 6, 4, 10], ![0, 11, 1, 2, 3, 5], ![0, 11, 1, 2, 7, 5], ![0, 11, 1, 2, 7, 9], ![0, 11, 12, 13, 2, 3], ![0, 11, 14, 2, 3, 5], ![0, 11, 14, 2, 7, 5], ![0, 11, 14, 13, 2, 3], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 4, 5], ![0, 15, 2, 6, 7, 5], ![0, 15, 14, 2, 3, 5], ![0, 15, 14, 2, 7, 5], ![0, 15, 14, 13, 2, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [0, 5, 8, 12, 15, 18], [1, 2, 6, 7, 9, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1, 2], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 39⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨0, 94⟩], ⟨0, 99708⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 76488⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [8, 9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨111000, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [12, 13, 18, 19], [14, 20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 236⟩⟩, [16], [17]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [0, 0, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [0, 9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 13, 13, 12, 12, 12, 12, 12, 12], [0, 14, 12, 12, 12, 12, 12, 12], [14, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [0, 0, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [0, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0700 w150MassD6Chunk0700_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0700 w150MassD6Chunk0700_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0701 w150MassD6Chunk0701_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0701 w150MassD6Chunk0701_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0701 w150MassD6Chunk0701_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0701 w150MassD6Chunk0701_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0701 w150MassD6Chunk0701_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0702 w150MassD6Chunk0702_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0702 w150MassD6Chunk0702_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0702 w150MassD6Chunk0702_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0702 w150MassD6Chunk0702_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0702 w150MassD6Chunk0702_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0703 w150MassD6Chunk0703_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912078858486723826487054754449723875836592932740082181939425686120447344640⟩

theorem w150D6Packet0402_misc : w150D6Packet0402Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0402_vertices01 : sliceAll w150D6Packet0402Packet.geometry.vertices (fastVertexTest w150D6Packet0402Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0402_vertices02 : sliceAll w150D6Packet0402Packet.geometry.vertices (fastVertexTest w150D6Packet0402Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0402_vertices03 : sliceAll w150D6Packet0402Packet.geometry.vertices (fastVertexTest w150D6Packet0402Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0402_vertices04 : sliceAll w150D6Packet0402Packet.geometry.vertices (fastVertexTest w150D6Packet0402Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0402_vertices_all : sliceLedger w150D6Packet0402Packet.geometry.vertices (fastVertexTest w150D6Packet0402Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0402_vertices01, w150D6Packet0402_vertices02, w150D6Packet0402_vertices03, w150D6Packet0402_vertices04] <;> decide

theorem w150D6Packet0402_vertices_all_standard : sliceLedger w150D6Packet0402Packet.geometry.vertices (w150D6Packet0402Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0402_vertices_all

theorem w150D6Packet0402_planes01 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0402_planes02 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0402_planes03 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0402_planes04 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0402_planes05 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0402_planes06 : sliceAll w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0402_planes_all : sliceLedger w150D6Packet0402Packet.geometry.planes (fun G => G.check w150D6Packet0402Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0402_planes01, w150D6Packet0402_planes02, w150D6Packet0402_planes03, w150D6Packet0402_planes04, w150D6Packet0402_planes05, w150D6Packet0402_planes06] <;> decide

theorem w150D6Packet0402_pairs01 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs02 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs03 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs04 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs05 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs06 : sliceAll (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0402_pairs_all : sliceLedger (List.range w150D6Packet0402Packet.geometry.faces.length) w150D6Packet0402Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0402_pairs01, w150D6Packet0402_pairs02, w150D6Packet0402_pairs03, w150D6Packet0402_pairs04, w150D6Packet0402_pairs05, w150D6Packet0402_pairs06] <;> decide

theorem w150D6Packet0402_volumes01 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes02 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes03 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes04 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes05 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes06 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes07 : sliceAll (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0402_volumes_all : sliceLedger (List.finRange w150D6Packet0402Packet.masses.length) (w150D6Packet0402Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0402_volumes01, w150D6Packet0402_volumes02, w150D6Packet0402_volumes03, w150D6Packet0402_volumes04, w150D6Packet0402_volumes05, w150D6Packet0402_volumes06, w150D6Packet0402_volumes07] <;> decide

def w150D6Packet0402 : List (ChamberPacket 5) := [w150D6Packet0402Packet]

theorem w150D6Packet0402_checked : w150D6Packet0402.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0402_misc w150D6Packet0402_vertices_all_standard w150D6Packet0402_planes_all w150D6Packet0402_pairs_all w150D6Packet0402_volumes_all, rfl⟩

theorem w150D6Packet0402_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0402) 32651735040000000000000 220434969600 = true := by decide +kernel


end Goldbach.DS7.Finite
