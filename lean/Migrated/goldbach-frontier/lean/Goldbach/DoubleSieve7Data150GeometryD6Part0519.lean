import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part150
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0519Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7336, 7376, 8172, 10600, 10784, 13332], 16⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 5, 6], ![0, 1, 3, 4, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 3, 4, 5, 6], ![0, 9, 3, 4, 7, 6], ![0, 9, 3, 7, 6, 8], ![0, 9, 11, 12, 5, 6], ![0, 9, 11, 12, 13, 6], ![0, 9, 11, 4, 5, 6], ![0, 9, 11, 4, 7, 6], ![0, 9, 11, 14, 13, 6], ![0, 9, 11, 14, 7, 6], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨44916, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [4, 7, 8, 9, 16], [5, 6, 10, 11, 12, 13, 14, 15, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [5, 10, 11, 14, 17], [6, 12, 13, 15, 18]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨106, 0⟩], ⟨76152, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨106, 0⟩], ⟨56544, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 28⟩], ⟨0, 8604⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨38, 0⟩], ⟨45960, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [11, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 8, 8, 8, 8], [12, 9, 9, 13, 13, 8, 8, 8, 8], [9, 9, 13, 13, 8, 8, 8, 8], [14, 15, 15, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [5, 5, 16], [9, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨12, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209536933151512757333016625570457302509719388160⟩

theorem w150D6Packet0519_misc : w150D6Packet0519Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0519_vertices01 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0519_vertices02 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0519_vertices03 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0519_vertices04 : sliceAll w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0519_vertices_all : sliceLedger w150D6Packet0519Packet.geometry.vertices (fastVertexTest w150D6Packet0519Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_vertices01, w150D6Packet0519_vertices02, w150D6Packet0519_vertices03, w150D6Packet0519_vertices04] <;> decide

theorem w150D6Packet0519_vertices_all_standard : sliceLedger w150D6Packet0519Packet.geometry.vertices (w150D6Packet0519Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0519_vertices_all

theorem w150D6Packet0519_planes01 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0519_planes02 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0519_planes03 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0519_planes04 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0519_planes05 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0519_planes06 : sliceAll w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0519_planes_all : sliceLedger w150D6Packet0519Packet.geometry.planes (fun G => G.check w150D6Packet0519Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_planes01, w150D6Packet0519_planes02, w150D6Packet0519_planes03, w150D6Packet0519_planes04, w150D6Packet0519_planes05, w150D6Packet0519_planes06] <;> decide

theorem w150D6Packet0519_pairs01 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0519_pairs02 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0519_pairs03 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0519_pairs04 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0519_pairs05 : sliceAll (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0519_pairs_all : sliceLedger (List.range w150D6Packet0519Packet.geometry.faces.length) w150D6Packet0519Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_pairs01, w150D6Packet0519_pairs02, w150D6Packet0519_pairs03, w150D6Packet0519_pairs04, w150D6Packet0519_pairs05] <;> decide

theorem w150D6Packet0519_volumes01 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes02 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes03 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes04 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes05 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes06 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes07 : sliceAll (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0519_volumes_all : sliceLedger (List.finRange w150D6Packet0519Packet.masses.length) (w150D6Packet0519Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0519_volumes01, w150D6Packet0519_volumes02, w150D6Packet0519_volumes03, w150D6Packet0519_volumes04, w150D6Packet0519_volumes05, w150D6Packet0519_volumes06, w150D6Packet0519_volumes07] <;> decide

def w150D6Packet0519 : List (ChamberPacket 5) := [w150D6Packet0519Packet]

theorem w150D6Packet0519_checked : w150D6Packet0519.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0519_misc w150D6Packet0519_vertices_all_standard w150D6Packet0519_planes_all w150D6Packet0519_pairs_all w150D6Packet0519_volumes_all, rfl⟩

theorem w150D6Packet0519_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0519) 32651735040000000000000 3527193600 = true := by decide +kernel


end Goldbach.DS7.Finite
