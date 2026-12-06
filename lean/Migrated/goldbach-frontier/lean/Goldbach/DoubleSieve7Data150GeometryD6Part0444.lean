import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part129
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0444Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7734, 8200, 8481, 9423, 10848, 12914], 16⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 9], ![0, 1, 8, 2, 10, 9], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 11, 12, 1, 8, 5], ![0, 11, 12, 1, 4, 5], ![0, 11, 12, 13, 8, 5], ![0, 11, 14, 13, 8, 5], ![0, 11, 14, 8, 7, 5], ![0, 11, 1, 8, 7, 5], ![0, 11, 1, 6, 4, 5], ![0, 11, 1, 6, 7, 5], ![0, 15, 1, 8, 3, 9], ![0, 15, 1, 8, 3, 5], ![0, 15, 1, 3, 4, 5], ![0, 15, 12, 1, 8, 5], ![0, 15, 12, 1, 4, 5], ![0, 15, 12, 13, 8, 5]], [
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [0, 5], [1, 2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 111576⟩⟩, [0, 1, 2, 3, 4, 5, 6], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨133422, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩], ⟨54660, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [3, 4, 15], [5, 6, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨49, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [7, 18], [8, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 49⟩, ⟨0, 57⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 18, 19], [9, 20]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨147768, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 147768⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨57624, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨0, 12⟩], ⟨23148, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 57⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [15, 16, 17], [18, 19, 20]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [0, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [7, 8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 12, 12, 12, 11, 11, 11, 11, 11, 11], [12, 12, 12, 11, 11, 11, 11, 11, 11], [13, 13, 11, 11, 11, 11, 11, 11], [4, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [6, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698750491497683616358280820932990078510925086720⟩

theorem w150D6Packet0444_misc : w150D6Packet0444Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0444_vertices01 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0444_vertices02 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0444_vertices03 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0444_vertices04 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0444_vertices_all : sliceLedger w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_vertices01, w150D6Packet0444_vertices02, w150D6Packet0444_vertices03, w150D6Packet0444_vertices04] <;> decide

theorem w150D6Packet0444_vertices_all_standard : sliceLedger w150D6Packet0444Packet.geometry.vertices (w150D6Packet0444Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0444_vertices_all

theorem w150D6Packet0444_planes01 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0444_planes02 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0444_planes03 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0444_planes04 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0444_planes05 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0444_planes06 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0444_planes_all : sliceLedger w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_planes01, w150D6Packet0444_planes02, w150D6Packet0444_planes03, w150D6Packet0444_planes04, w150D6Packet0444_planes05, w150D6Packet0444_planes06] <;> decide

theorem w150D6Packet0444_pairs01 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs02 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs03 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs04 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs05 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs06 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0444_pairs_all : sliceLedger (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_pairs01, w150D6Packet0444_pairs02, w150D6Packet0444_pairs03, w150D6Packet0444_pairs04, w150D6Packet0444_pairs05, w150D6Packet0444_pairs06] <;> decide

theorem w150D6Packet0444_volumes01 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes02 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes03 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes04 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes05 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes06 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes07 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0444_volumes_all : sliceLedger (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_volumes01, w150D6Packet0444_volumes02, w150D6Packet0444_volumes03, w150D6Packet0444_volumes04, w150D6Packet0444_volumes05, w150D6Packet0444_volumes06, w150D6Packet0444_volumes07] <;> decide

def w150D6Packet0444 : List (ChamberPacket 5) := [w150D6Packet0444Packet]

theorem w150D6Packet0444_checked : w150D6Packet0444.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0444_misc w150D6Packet0444_vertices_all_standard w150D6Packet0444_planes_all w150D6Packet0444_pairs_all w150D6Packet0444_volumes_all, rfl⟩

theorem w150D6Packet0444_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0444) 32651735040000000000000 81068889600 = true := by decide +kernel


end Goldbach.DS7.Finite
