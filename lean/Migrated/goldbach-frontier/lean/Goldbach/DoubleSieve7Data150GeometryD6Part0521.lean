import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part150
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0521Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7328, 7940, 9100, 10592, 10848, 11792], 16⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 6], ![0, 1, 8, 2, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 4, 6, 7], ![0, 9, 2, 4, 5, 6], ![0, 9, 4, 10, 11, 12], ![0, 9, 4, 10, 13, 11], ![0, 9, 4, 6, 11, 12], ![0, 9, 4, 6, 7, 12], ![0, 9, 4, 5, 13, 11], ![0, 9, 4, 5, 6, 11], ![0, 9, 3, 4, 10, 13], ![0, 9, 3, 4, 5, 13], ![0, 9, 3, 14, 10, 13], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 6, 11, 12], ![0, 15, 9, 6, 7, 12]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [1, 5, 7, 9, 10], [2, 6, 8, 11, 12]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1849⟩, ⟨0, 16⟩, ⟨360, 0⟩, ⟨0, 2021⟩, ⟨0, 2021⟩], ⟨0, 3367416⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1849⟩, ⟨0, 16⟩, ⟨360, 0⟩, ⟨0, 6815⟩, ⟨0, 2021⟩], ⟨0, 6531456⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 76488⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 42828⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨88656, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33660⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 1, 1, 1], [4, 7, 7, 8, 8, 9, 9, 9, 1, 1, 1, 1], [7, 7, 8, 8, 9, 9, 9, 1, 1, 1, 1], [10, 4, 4, 9, 9, 9, 1, 1, 1, 1], [4, 4, 9, 9, 9, 1, 1, 1, 1], [11, 9, 9, 9, 1, 1, 1, 1], [9, 9, 9, 1, 1, 1, 1], [12, 13, 1, 1, 1, 1], [13, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0899 w150MassD6Chunk0899_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0900 w150MassD6Chunk0900_checked ⟨8, by decide⟩],
    161390602950985728260058146049066237407203956890372688881953077948253804447950313462752835649926982618514613801599369216⟩

theorem w150D6Packet0521_misc : w150D6Packet0521Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0521_vertices01 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0521_vertices02 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0521_vertices03 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0521_vertices04 : sliceAll w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0521_vertices_all : sliceLedger w150D6Packet0521Packet.geometry.vertices (fastVertexTest w150D6Packet0521Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_vertices01, w150D6Packet0521_vertices02, w150D6Packet0521_vertices03, w150D6Packet0521_vertices04] <;> decide

theorem w150D6Packet0521_vertices_all_standard : sliceLedger w150D6Packet0521Packet.geometry.vertices (w150D6Packet0521Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0521_vertices_all

theorem w150D6Packet0521_planes01 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0521_planes02 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0521_planes03 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0521_planes04 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0521_planes05 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0521_planes06 : sliceAll w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0521_planes_all : sliceLedger w150D6Packet0521Packet.geometry.planes (fun G => G.check w150D6Packet0521Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_planes01, w150D6Packet0521_planes02, w150D6Packet0521_planes03, w150D6Packet0521_planes04, w150D6Packet0521_planes05, w150D6Packet0521_planes06] <;> decide

theorem w150D6Packet0521_pairs01 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0521_pairs02 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0521_pairs03 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0521_pairs04 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0521_pairs05 : sliceAll (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0521_pairs_all : sliceLedger (List.range w150D6Packet0521Packet.geometry.faces.length) w150D6Packet0521Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_pairs01, w150D6Packet0521_pairs02, w150D6Packet0521_pairs03, w150D6Packet0521_pairs04, w150D6Packet0521_pairs05] <;> decide

theorem w150D6Packet0521_volumes01 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes02 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes03 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes04 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes05 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes06 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes07 : sliceAll (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0521_volumes_all : sliceLedger (List.finRange w150D6Packet0521Packet.masses.length) (w150D6Packet0521Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0521_volumes01, w150D6Packet0521_volumes02, w150D6Packet0521_volumes03, w150D6Packet0521_volumes04, w150D6Packet0521_volumes05, w150D6Packet0521_volumes06, w150D6Packet0521_volumes07] <;> decide

def w150D6Packet0521 : List (ChamberPacket 5) := [w150D6Packet0521Packet]

theorem w150D6Packet0521_checked : w150D6Packet0521.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0521_misc w150D6Packet0521_vertices_all_standard w150D6Packet0521_planes_all w150D6Packet0521_pairs_all w150D6Packet0521_volumes_all, rfl⟩

theorem w150D6Packet0521_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0521) 32651735040000000000000 32754585600 = true := by decide +kernel


end Goldbach.DS7.Finite
