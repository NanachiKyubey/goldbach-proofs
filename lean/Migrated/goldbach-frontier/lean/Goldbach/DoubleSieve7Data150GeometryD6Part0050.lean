import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part011
import Goldbach.DoubleSieve7Data150MassD6Part012
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0050Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13653, 13829, 13917, 14056, 14769, 16176], 24⟩, [⟨![2928, 2928, 2928, 2928, 2928, 3360], 5⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![2924, 2924, 2924, 2924, 2924, 3380], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 10, 4], ![0, 1, 11, 2, 3, 4], ![0, 1, 11, 2, 6, 4], ![0, 1, 11, 9, 3, 4], ![0, 1, 11, 9, 10, 4], ![0, 1, 11, 12, 6, 4], ![0, 1, 11, 12, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 3, 4], ![0, 15, 8, 9, 10, 4]], [
      ⟨⟨![⟨45, 0⟩, ⟨75, 0⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨131760, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 47⟩], ⟨0, 131760⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩], ⟨43920, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 13⟩], ⟨0, 43920⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 54⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 166896⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨75, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨47, 0⟩], ⟨131760, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 90⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [3, 17], [4, 5, 18, 19]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨166896, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [4, 8, 18], [5, 9, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩], ⟨43920, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨166896, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 98⟩], ⟨0, 275232⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [9, 1, 1, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [8, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 17, 17], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0066 w150MassD6Chunk0066_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨16, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817933570282633033735784915992862435434173562880⟩

theorem w150D6Packet0050_misc : w150D6Packet0050Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0050_vertices01 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0050_vertices02 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0050_vertices03 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0050_vertices04 : sliceAll w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0050_vertices_all : sliceLedger w150D6Packet0050Packet.geometry.vertices (fastVertexTest w150D6Packet0050Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_vertices01, w150D6Packet0050_vertices02, w150D6Packet0050_vertices03, w150D6Packet0050_vertices04] <;> decide

theorem w150D6Packet0050_vertices_all_standard : sliceLedger w150D6Packet0050Packet.geometry.vertices (w150D6Packet0050Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0050_vertices_all

theorem w150D6Packet0050_planes01 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes02 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes03 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes04 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes05 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes06 : sliceAll w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0050_planes_all : sliceLedger w150D6Packet0050Packet.geometry.planes (fun G => G.check w150D6Packet0050Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_planes01, w150D6Packet0050_planes02, w150D6Packet0050_planes03, w150D6Packet0050_planes04, w150D6Packet0050_planes05, w150D6Packet0050_planes06] <;> decide

theorem w150D6Packet0050_pairs01 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0050_pairs02 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0050_pairs03 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0050_pairs04 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0050_pairs05 : sliceAll (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0050_pairs_all : sliceLedger (List.range w150D6Packet0050Packet.geometry.faces.length) w150D6Packet0050Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_pairs01, w150D6Packet0050_pairs02, w150D6Packet0050_pairs03, w150D6Packet0050_pairs04, w150D6Packet0050_pairs05] <;> decide

theorem w150D6Packet0050_volumes01 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes02 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes03 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes04 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes05 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes06 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes07 : sliceAll (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0050_volumes_all : sliceLedger (List.finRange w150D6Packet0050Packet.masses.length) (w150D6Packet0050Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0050_volumes01, w150D6Packet0050_volumes02, w150D6Packet0050_volumes03, w150D6Packet0050_volumes04, w150D6Packet0050_volumes05, w150D6Packet0050_volumes06, w150D6Packet0050_volumes07] <;> decide

def w150D6Packet0050 : List (ChamberPacket 5) := [w150D6Packet0050Packet]

theorem w150D6Packet0050_checked : w150D6Packet0050.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0050_misc w150D6Packet0050_vertices_all_standard w150D6Packet0050_planes_all w150D6Packet0050_pairs_all w150D6Packet0050_volumes_all, rfl⟩

theorem w150D6Packet0050_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0050) 32651735040000000000000 30360781440 = true := by decide +kernel


end Goldbach.DS7.Finite
