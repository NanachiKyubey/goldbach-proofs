import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part081
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0293Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8568, 8676, 9288, 11628, 11988, 14652], 18⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 6, 8, 5], ![0, 1, 2, 6, 9, 8], ![0, 1, 10, 7, 4, 5], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 12, 2, 7, 8], ![0, 1, 12, 2, 9, 8], ![0, 1, 12, 10, 7, 8], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 3, 6, 5], ![0, 13, 1, 11, 4, 5], ![0, 13, 3, 4, 14, 15], ![0, 13, 3, 4, 5, 15], ![0, 13, 3, 6, 5, 15], ![0, 2, 3, 4, 14, 15], ![0, 2, 3, 4, 5, 15], ![0, 2, 3, 6, 5, 15], ![0, 2, 7, 4, 14, 15], ![0, 2, 7, 4, 5, 15], ![0, 2, 7, 16, 14, 15], ![0, 2, 7, 16, 17, 15], ![0, 2, 7, 8, 5, 15], ![0, 2, 7, 8, 17, 15], ![0, 2, 6, 8, 5, 15], ![0, 2, 6, 8, 17, 15], ![0, 2, 6, 9, 8, 17]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 255⟩, ⟨0, 52⟩, ⟨0, 341⟩, ⟨0, 494⟩], ⟨0, 682140⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32172⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩, ⟨38, 0⟩], ⟨54300, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 0⟩, ⟨0, 52⟩, ⟨0, 137⟩, ⟨0, 494⟩], ⟨0, 547500⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 16848⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨0, 2124⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 16848⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨22776, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 20136⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [18, 21], [19, 22]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 32520⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 5⟩], ⟨15360, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 21300⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 26580⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 9⟩], ⟨18000, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 13⟩], ⟨0, 3300⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 41100⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [19, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [21, 21, 21, 21, 21, 21, 22, 22, 22], [19, 23, 23, 22, 22, 24, 24, 24], [23, 23, 22, 22, 24, 24, 24], [22, 25, 25, 24, 24, 24], [25, 25, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 28], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055957910447036769247263568418816127607840440320⟩

theorem w150D6Packet0293_misc : w150D6Packet0293Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0293_vertices01 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0293_vertices02 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0293_vertices03 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0293_vertices04 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0293_vertices05 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0293_vertices_all : sliceLedger w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_vertices01, w150D6Packet0293_vertices02, w150D6Packet0293_vertices03, w150D6Packet0293_vertices04, w150D6Packet0293_vertices05] <;> decide

theorem w150D6Packet0293_vertices_all_standard : sliceLedger w150D6Packet0293Packet.geometry.vertices (w150D6Packet0293Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0293_vertices_all

theorem w150D6Packet0293_planes01 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes02 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes03 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes04 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes05 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes06 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes07 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes08 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes09 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0293_planes10 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0293_planes_all : sliceLedger w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_planes01, w150D6Packet0293_planes02, w150D6Packet0293_planes03, w150D6Packet0293_planes04, w150D6Packet0293_planes05, w150D6Packet0293_planes06, w150D6Packet0293_planes07, w150D6Packet0293_planes08, w150D6Packet0293_planes09, w150D6Packet0293_planes10] <;> decide

theorem w150D6Packet0293_pairs01 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs02 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs03 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs04 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs05 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs06 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs07 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs08 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0293_pairs_all : sliceLedger (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_pairs01, w150D6Packet0293_pairs02, w150D6Packet0293_pairs03, w150D6Packet0293_pairs04, w150D6Packet0293_pairs05, w150D6Packet0293_pairs06, w150D6Packet0293_pairs07, w150D6Packet0293_pairs08] <;> decide

theorem w150D6Packet0293_volumes01 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes02 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes03 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes04 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes05 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes06 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes07 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes08 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes09 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes10 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0293_volumes_all : sliceLedger (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_volumes01, w150D6Packet0293_volumes02, w150D6Packet0293_volumes03, w150D6Packet0293_volumes04, w150D6Packet0293_volumes05, w150D6Packet0293_volumes06, w150D6Packet0293_volumes07, w150D6Packet0293_volumes08, w150D6Packet0293_volumes09, w150D6Packet0293_volumes10] <;> decide

def w150D6Packet0293 : List (ChamberPacket 5) := [w150D6Packet0293Packet]

theorem w150D6Packet0293_checked : w150D6Packet0293.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0293_misc w150D6Packet0293_vertices_all_standard w150D6Packet0293_planes_all w150D6Packet0293_pairs_all w150D6Packet0293_volumes_all, rfl⟩

theorem w150D6Packet0293_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0293) 32651735040000000000000 188228966400 = true := by decide +kernel


end Goldbach.DS7.Finite
