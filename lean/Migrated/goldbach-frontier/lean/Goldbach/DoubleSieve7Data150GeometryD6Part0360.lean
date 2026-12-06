import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part106
import Goldbach.DoubleSieve7Data150MassD6Part107
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0360Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7485, 7863, 8946, 9518, 10784, 13004], 16⟩, [⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 3, 6, 4, 5], ![0, 13, 3, 6, 7, 5], ![0, 13, 3, 8, 6, 7], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32928⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨279420, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨139710, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨139710, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 424⟩], ⟨0, 304608⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 424⟩], ⟨0, 320112⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3486, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨80448, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24132, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 1, 1, 1], [10, 11, 11, 11, 11, 11, 11, 1, 1, 1], [11, 11, 11, 11, 11, 11, 1, 1, 1], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0635 w150MassD6Chunk0635_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0636 w150MassD6Chunk0636_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660614322885869807153830904526115163673210517973980331128716846634151138467606691840⟩

theorem w150D6Packet0360_misc : w150D6Packet0360Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0360_vertices01 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0360_vertices02 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0360_vertices03 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0360_vertices04 : sliceAll w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0360_vertices_all : sliceLedger w150D6Packet0360Packet.geometry.vertices (fastVertexTest w150D6Packet0360Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_vertices01, w150D6Packet0360_vertices02, w150D6Packet0360_vertices03, w150D6Packet0360_vertices04] <;> decide

theorem w150D6Packet0360_vertices_all_standard : sliceLedger w150D6Packet0360Packet.geometry.vertices (w150D6Packet0360Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0360_vertices_all

theorem w150D6Packet0360_planes01 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0360_planes02 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0360_planes03 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0360_planes04 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0360_planes05 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0360_planes06 : sliceAll w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0360_planes_all : sliceLedger w150D6Packet0360Packet.geometry.planes (fun G => G.check w150D6Packet0360Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_planes01, w150D6Packet0360_planes02, w150D6Packet0360_planes03, w150D6Packet0360_planes04, w150D6Packet0360_planes05, w150D6Packet0360_planes06] <;> decide

theorem w150D6Packet0360_pairs01 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0360_pairs02 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0360_pairs03 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0360_pairs04 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0360_pairs05 : sliceAll (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0360_pairs_all : sliceLedger (List.range w150D6Packet0360Packet.geometry.faces.length) w150D6Packet0360Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_pairs01, w150D6Packet0360_pairs02, w150D6Packet0360_pairs03, w150D6Packet0360_pairs04, w150D6Packet0360_pairs05] <;> decide

theorem w150D6Packet0360_volumes01 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes02 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes03 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes04 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes05 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes06 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes07 : sliceAll (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0360_volumes_all : sliceLedger (List.finRange w150D6Packet0360Packet.masses.length) (w150D6Packet0360Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0360_volumes01, w150D6Packet0360_volumes02, w150D6Packet0360_volumes03, w150D6Packet0360_volumes04, w150D6Packet0360_volumes05, w150D6Packet0360_volumes06, w150D6Packet0360_volumes07] <;> decide

def w150D6Packet0360 : List (ChamberPacket 5) := [w150D6Packet0360Packet]

theorem w150D6Packet0360_checked : w150D6Packet0360.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0360_misc w150D6Packet0360_vertices_all_standard w150D6Packet0360_planes_all w150D6Packet0360_pairs_all w150D6Packet0360_volumes_all, rfl⟩

theorem w150D6Packet0360_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0360) 32651735040000000000000 635592117600 = true := by decide +kernel


end Goldbach.DS7.Finite
