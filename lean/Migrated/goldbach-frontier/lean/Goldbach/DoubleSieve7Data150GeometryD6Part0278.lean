import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part075
import Goldbach.DoubleSieve7Data150MassD6Part076
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0278Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7473, 7827, 9042, 9582, 10656, 13020], 16⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 8736⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 17, 18, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4368⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 2184⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨32, 0⟩], ⟨91872, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨45936, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨22968, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨2448, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 9, 9, 9, 9, 9, 9, 1, 1, 1], [9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [8, 13, 13, 12, 12, 12], [13, 13, 12, 12, 12], [10, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0451 w150MassD6Chunk0451_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0452 w150MassD6Chunk0452_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0453 w150MassD6Chunk0453_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617712301059881592866861548227896520823238008841959940603640807424⟩

theorem w150D6Packet0278_misc : w150D6Packet0278Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0278_vertices01 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0278_vertices02 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0278_vertices03 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0278_vertices04 : sliceAll w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0278_vertices_all : sliceLedger w150D6Packet0278Packet.geometry.vertices (fastVertexTest w150D6Packet0278Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_vertices01, w150D6Packet0278_vertices02, w150D6Packet0278_vertices03, w150D6Packet0278_vertices04] <;> decide

theorem w150D6Packet0278_vertices_all_standard : sliceLedger w150D6Packet0278Packet.geometry.vertices (w150D6Packet0278Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0278_vertices_all

theorem w150D6Packet0278_planes01 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0278_planes02 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0278_planes03 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0278_planes04 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0278_planes05 : sliceAll w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 12 2 = true := by
  decide +kernel

theorem w150D6Packet0278_planes_all : sliceLedger w150D6Packet0278Packet.geometry.planes (fun G => G.check w150D6Packet0278Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_planes01, w150D6Packet0278_planes02, w150D6Packet0278_planes03, w150D6Packet0278_planes04, w150D6Packet0278_planes05] <;> decide

theorem w150D6Packet0278_pairs01 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0278_pairs02 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0278_pairs03 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0278_pairs04 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0278_pairs05 : sliceAll (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0278_pairs_all : sliceLedger (List.range w150D6Packet0278Packet.geometry.faces.length) w150D6Packet0278Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_pairs01, w150D6Packet0278_pairs02, w150D6Packet0278_pairs03, w150D6Packet0278_pairs04, w150D6Packet0278_pairs05] <;> decide

theorem w150D6Packet0278_volumes01 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes02 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes03 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes04 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes05 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes06 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes07 : sliceAll (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0278_volumes_all : sliceLedger (List.finRange w150D6Packet0278Packet.masses.length) (w150D6Packet0278Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0278_volumes01, w150D6Packet0278_volumes02, w150D6Packet0278_volumes03, w150D6Packet0278_volumes04, w150D6Packet0278_volumes05, w150D6Packet0278_volumes06, w150D6Packet0278_volumes07] <;> decide

def w150D6Packet0278 : List (ChamberPacket 5) := [w150D6Packet0278Packet]

theorem w150D6Packet0278_checked : w150D6Packet0278.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0278_misc w150D6Packet0278_vertices_all_standard w150D6Packet0278_planes_all w150D6Packet0278_pairs_all w150D6Packet0278_volumes_all, rfl⟩

theorem w150D6Packet0278_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0278) 32651735040000000000000 1684450144800 = true := by decide +kernel


end Goldbach.DS7.Finite
