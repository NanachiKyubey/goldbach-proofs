import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part140
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0497Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8264, 9340, 10996, 11936, 12120, 12144], 18⟩, [⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 7, 8, 9, 10], ![0, 1, 7, 6, 9, 10], ![0, 1, 7, 6, 5, 10], ![0, 1, 11, 12, 4, 5], ![0, 1, 11, 12, 5, 10], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 6, 9, 10], ![0, 1, 11, 6, 5, 10], ![0, 13, 11, 12, 4, 5], ![0, 13, 11, 12, 5, 10], ![0, 13, 11, 3, 4, 5], ![0, 13, 11, 3, 6, 5], ![0, 13, 11, 6, 9, 10], ![0, 13, 11, 6, 5, 10], ![0, 13, 14, 12, 4, 5], ![0, 13, 14, 12, 5, 10], ![0, 13, 14, 15, 4, 5], ![0, 13, 16, 3, 4, 5], ![0, 13, 16, 3, 6, 5], ![0, 13, 16, 15, 4, 5], ![0, 17, 16, 3, 4, 5], ![0, 17, 16, 3, 6, 5], ![0, 17, 16, 15, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 6, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7656, 0⟩⟩, [0, 6, 7, 8, 12, 13, 14, 21, 24, 27], [1, 9, 10, 11, 15, 16, 17, 22, 25, 28]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 27, 28], [2, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 39792⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 48⟩, ⟨0, 47⟩], ⟨0, 140784⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 88368⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6312⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 73⟩], ⟨0, 118608⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10032, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩, ⟨48, 0⟩, ⟨96, 0⟩], ⟨173712, 0⟩⟩, [6, 7, 12, 13], [8, 9, 14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨27720, 0⟩⟩, [8, 9, 14, 15], [10, 11, 16, 17]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 92⟩, ⟨0, 88⟩, ⟨0, 90⟩, ⟨0, 180⟩], ⟨0, 344520⟩⟩, [10, 16], [11, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22, 24, 25], [18, 19, 20, 23, 26]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 60060⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133812, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 25872⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨165396, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 0, 0, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [10, 10, 0, 0, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [0, 11, 11, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 11, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [9, 16, 17, 17, 17, 15, 15, 15, 15, 15, 15], [16, 17, 17, 17, 15, 15, 15, 15, 15, 15], [17, 17, 17, 15, 15, 15, 15, 15, 15], [0, 13, 15, 15, 15, 15, 15, 15], [13, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [0, 13, 18, 18, 18], [13, 18, 18, 18], [18, 18, 18], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0835 w150MassD6Chunk0835_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0836 w150MassD6Chunk0836_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0837 w150MassD6Chunk0837_checked ⟨4, by decide⟩],
    161390602950985728260058146049082151751243354460437485830788718976954295789465079873142500333720716220454086765579337728⟩

theorem w150D6Packet0497_misc : w150D6Packet0497Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0497_vertices01 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0497_vertices02 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0497_vertices03 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0497_vertices04 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0497_vertices05 : sliceAll w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0497_vertices_all : sliceLedger w150D6Packet0497Packet.geometry.vertices (fastVertexTest w150D6Packet0497Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_vertices01, w150D6Packet0497_vertices02, w150D6Packet0497_vertices03, w150D6Packet0497_vertices04, w150D6Packet0497_vertices05] <;> decide

theorem w150D6Packet0497_vertices_all_standard : sliceLedger w150D6Packet0497Packet.geometry.vertices (w150D6Packet0497Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0497_vertices_all

theorem w150D6Packet0497_planes01 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes02 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes03 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes04 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes05 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes06 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0497_planes07 : sliceAll w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0497_planes_all : sliceLedger w150D6Packet0497Packet.geometry.planes (fun G => G.check w150D6Packet0497Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_planes01, w150D6Packet0497_planes02, w150D6Packet0497_planes03, w150D6Packet0497_planes04, w150D6Packet0497_planes05, w150D6Packet0497_planes06, w150D6Packet0497_planes07] <;> decide

theorem w150D6Packet0497_pairs01 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs02 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs03 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs04 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs05 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs06 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs07 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs08 : sliceAll (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0497_pairs_all : sliceLedger (List.range w150D6Packet0497Packet.geometry.faces.length) w150D6Packet0497Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_pairs01, w150D6Packet0497_pairs02, w150D6Packet0497_pairs03, w150D6Packet0497_pairs04, w150D6Packet0497_pairs05, w150D6Packet0497_pairs06, w150D6Packet0497_pairs07, w150D6Packet0497_pairs08] <;> decide

theorem w150D6Packet0497_volumes01 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes02 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes03 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes04 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes05 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes06 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes07 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes08 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes09 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes10 : sliceAll (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0497_volumes_all : sliceLedger (List.finRange w150D6Packet0497Packet.masses.length) (w150D6Packet0497Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0497_volumes01, w150D6Packet0497_volumes02, w150D6Packet0497_volumes03, w150D6Packet0497_volumes04, w150D6Packet0497_volumes05, w150D6Packet0497_volumes06, w150D6Packet0497_volumes07, w150D6Packet0497_volumes08, w150D6Packet0497_volumes09, w150D6Packet0497_volumes10] <;> decide

def w150D6Packet0497 : List (ChamberPacket 5) := [w150D6Packet0497Packet]

theorem w150D6Packet0497_checked : w150D6Packet0497.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0497_misc w150D6Packet0497_vertices_all_standard w150D6Packet0497_planes_all w150D6Packet0497_pairs_all w150D6Packet0497_volumes_all, rfl⟩

theorem w150D6Packet0497_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0497) 32651735040000000000000 1745971200 = true := by decide +kernel


end Goldbach.DS7.Finite
