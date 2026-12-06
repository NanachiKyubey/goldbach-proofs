import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0271Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10030, 10106, 10192, 10268, 11988, 12216], 18⟩, [⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 9, 6, 4], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 6, 4], ![0, 10, 11, 12, 6, 4], ![0, 10, 11, 12, 13, 6], ![0, 10, 11, 14, 2, 6], ![0, 10, 11, 14, 13, 6], ![0, 10, 8, 2, 3, 4], ![0, 10, 8, 2, 6, 4], ![0, 10, 8, 9, 6, 4], ![0, 10, 15, 12, 6, 4], ![0, 10, 15, 12, 13, 6], ![0, 10, 15, 9, 6, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 6, 7, 5], ![0, 11, 2, 6, 4, 5], ![0, 11, 12, 6, 7, 5], ![0, 11, 12, 6, 4, 5], ![0, 11, 12, 16, 7, 5], ![0, 11, 12, 16, 17, 7], ![0, 11, 12, 13, 6, 7], ![0, 11, 12, 13, 17, 7], ![0, 11, 14, 2, 6, 7], ![0, 11, 14, 13, 6, 7], ![0, 11, 14, 13, 17, 7]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 12], [4, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 4, 12, 13], [5, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [6, 7, 10, 12, 13, 14], [8, 9, 11, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 18, 19, 20], [10, 11, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [8, 15], [9, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9432, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [18, 19, 20, 27], [21, 22, 23, 24, 25, 26, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 10⟩], ⟨0, 27024⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 9480⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨9480, 0⟩⟩, [21, 22, 25, 28], [23, 24, 26, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 16, 17, 17, 17, 17, 17, 17, 9, 9, 9], [18, 17, 17, 17, 17, 17, 17, 9, 9, 9], [17, 17, 17, 17, 17, 17, 9, 9, 9], [19, 20, 20, 21, 21, 22, 22, 22], [20, 20, 21, 21, 22, 22, 22], [23, 24, 24, 22, 22, 22], [24, 24, 22, 22, 22], [20, 22, 22, 22], [22, 22, 22], [17, 17], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨40, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760064341693038976113050996918802980229817040896⟩

theorem w150D6Packet0271_misc : w150D6Packet0271Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0271_vertices01 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0271_vertices02 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0271_vertices03 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0271_vertices04 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0271_vertices05 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0271_vertices_all : sliceLedger w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_vertices01, w150D6Packet0271_vertices02, w150D6Packet0271_vertices03, w150D6Packet0271_vertices04, w150D6Packet0271_vertices05] <;> decide

theorem w150D6Packet0271_vertices_all_standard : sliceLedger w150D6Packet0271Packet.geometry.vertices (w150D6Packet0271Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0271_vertices_all

theorem w150D6Packet0271_planes01 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes02 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes03 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes04 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes05 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes06 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes07 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes08 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0271_planes09 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0271_planes_all : sliceLedger w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_planes01, w150D6Packet0271_planes02, w150D6Packet0271_planes03, w150D6Packet0271_planes04, w150D6Packet0271_planes05, w150D6Packet0271_planes06, w150D6Packet0271_planes07, w150D6Packet0271_planes08, w150D6Packet0271_planes09] <;> decide

theorem w150D6Packet0271_pairs01 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs02 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs03 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs04 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs05 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs06 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs07 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs08 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0271_pairs_all : sliceLedger (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_pairs01, w150D6Packet0271_pairs02, w150D6Packet0271_pairs03, w150D6Packet0271_pairs04, w150D6Packet0271_pairs05, w150D6Packet0271_pairs06, w150D6Packet0271_pairs07, w150D6Packet0271_pairs08] <;> decide

theorem w150D6Packet0271_volumes01 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes02 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes03 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes04 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes05 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes06 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes07 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes08 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes09 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes10 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0271_volumes_all : sliceLedger (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_volumes01, w150D6Packet0271_volumes02, w150D6Packet0271_volumes03, w150D6Packet0271_volumes04, w150D6Packet0271_volumes05, w150D6Packet0271_volumes06, w150D6Packet0271_volumes07, w150D6Packet0271_volumes08, w150D6Packet0271_volumes09, w150D6Packet0271_volumes10] <;> decide

def w150D6Packet0271 : List (ChamberPacket 5) := [w150D6Packet0271Packet]

theorem w150D6Packet0271_checked : w150D6Packet0271.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0271_misc w150D6Packet0271_vertices_all_standard w150D6Packet0271_planes_all w150D6Packet0271_pairs_all w150D6Packet0271_volumes_all, rfl⟩

theorem w150D6Packet0271_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0271) 32651735040000000000000 456192000 = true := by decide +kernel


end Goldbach.DS7.Finite
