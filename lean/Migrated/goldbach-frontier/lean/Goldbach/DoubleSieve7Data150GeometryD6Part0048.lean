import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part011
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0048Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 8968, 9008, 9654, 10258, 10784], 16⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 22440⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 99132⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [2, 5, 7, 9, 10], [3, 6, 8, 11, 12]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 38064⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 39⟩, ⟨0, 43⟩], ⟨0, 120048⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 40⟩, ⟨0, 39⟩, ⟨0, 37⟩, ⟨0, 41⟩], ⟨0, 114192⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 38064⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 35⟩, ⟨0, 39⟩], ⟨0, 108336⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨45756, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7], [8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7], [11, 4, 4, 10, 10, 10, 7, 7, 7, 7], [4, 4, 10, 10, 10, 7, 7, 7, 7], [12, 10, 10, 10, 7, 7, 7, 7], [10, 10, 10, 7, 7, 7, 7], [13, 13, 7, 7, 7, 7], [11, 7, 7, 7, 7], [7, 7, 7, 7], [14, 14, 14], [13, 13], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0064 w150MassD6Chunk0064_checked ⟨47, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984923836090576817175170721311780759344250662234430570181427200⟩

theorem w150D6Packet0048_misc : w150D6Packet0048Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0048_vertices01 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0048_vertices02 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0048_vertices03 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0048_vertices04 : sliceAll w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0048_vertices_all : sliceLedger w150D6Packet0048Packet.geometry.vertices (fastVertexTest w150D6Packet0048Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_vertices01, w150D6Packet0048_vertices02, w150D6Packet0048_vertices03, w150D6Packet0048_vertices04] <;> decide

theorem w150D6Packet0048_vertices_all_standard : sliceLedger w150D6Packet0048Packet.geometry.vertices (w150D6Packet0048Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0048_vertices_all

theorem w150D6Packet0048_planes01 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0048_planes02 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0048_planes03 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0048_planes04 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0048_planes05 : sliceAll w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0048_planes_all : sliceLedger w150D6Packet0048Packet.geometry.planes (fun G => G.check w150D6Packet0048Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_planes01, w150D6Packet0048_planes02, w150D6Packet0048_planes03, w150D6Packet0048_planes04, w150D6Packet0048_planes05] <;> decide

theorem w150D6Packet0048_pairs01 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0048_pairs02 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0048_pairs03 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0048_pairs04 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0048_pairs05 : sliceAll (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0048_pairs_all : sliceLedger (List.range w150D6Packet0048Packet.geometry.faces.length) w150D6Packet0048Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_pairs01, w150D6Packet0048_pairs02, w150D6Packet0048_pairs03, w150D6Packet0048_pairs04, w150D6Packet0048_pairs05] <;> decide

theorem w150D6Packet0048_volumes01 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes02 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes03 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes04 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes05 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes06 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes07 : sliceAll (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0048_volumes_all : sliceLedger (List.finRange w150D6Packet0048Packet.masses.length) (w150D6Packet0048Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0048_volumes01, w150D6Packet0048_volumes02, w150D6Packet0048_volumes03, w150D6Packet0048_volumes04, w150D6Packet0048_volumes05, w150D6Packet0048_volumes06, w150D6Packet0048_volumes07] <;> decide

def w150D6Packet0048 : List (ChamberPacket 5) := [w150D6Packet0048Packet]

theorem w150D6Packet0048_checked : w150D6Packet0048.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0048_misc w150D6Packet0048_vertices_all_standard w150D6Packet0048_planes_all w150D6Packet0048_pairs_all w150D6Packet0048_volumes_all, rfl⟩

theorem w150D6Packet0048_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0048) 32651735040000000000000 705772800 = true := by decide +kernel


end Goldbach.DS7.Finite
