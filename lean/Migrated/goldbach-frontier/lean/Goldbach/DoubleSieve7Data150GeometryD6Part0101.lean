import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0101Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12082, 12518, 12816, 13047, 13817, 14920], 22⟩, [⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 11, 12, 3, 13], ![0, 10, 11, 12, 2, 3], ![0, 10, 11, 3, 14, 13], ![0, 10, 11, 3, 6, 14], ![0, 10, 11, 2, 3, 6], ![0, 10, 11, 2, 7, 6], ![0, 10, 8, 2, 3, 6], ![0, 10, 8, 2, 7, 6], ![0, 10, 8, 9, 3, 6], ![0, 10, 9, 3, 14, 13], ![0, 10, 9, 3, 6, 14], ![0, 10, 9, 15, 14, 13], ![0, 11, 12, 3, 13, 16], ![0, 11, 12, 3, 16, 4], ![0, 11, 12, 2, 3, 4], ![0, 11, 3, 14, 13, 16], ![0, 11, 3, 14, 17, 16], ![0, 11, 3, 17, 16, 4], ![0, 11, 3, 17, 4, 5], ![0, 11, 3, 6, 14, 17], ![0, 11, 3, 6, 17, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 6, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 81360⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨86, 0⟩, ⟨0, 0⟩, ⟨86, 0⟩, ⟨31, 0⟩], ⟨118500, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [3, 12], [4, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 4, 12, 13], [5, 14]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [6, 18, 21, 22], [7, 19, 23, 24]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 90⟩, ⟨0, 4⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 69⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩, ⟨67, 0⟩, ⟨67, 0⟩], ⟨120600, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [8, 21, 22], [9, 25, 26]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩], ⟨131580, 0⟩⟩, [8, 9, 25], [10, 11, 26]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨90, 0⟩, ⟨131, 0⟩, ⟨41, 0⟩, ⟨98, 0⟩], ⟨263160, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨285, 0⟩, ⟨345, 0⟩, ⟨301, 0⟩, ⟨301, 0⟩, ⟨343, 0⟩], ⟨921060, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 345⟩, ⟨0, 275⟩, ⟨0, 327⟩, ⟨0, 343⟩], ⟨0, 921060⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨2145, 0⟩, ⟨1677, 0⟩, ⟨0, 0⟩, ⟨0, 688⟩, ⟨0, 248⟩], ⟨1568580, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 825⟩, ⟨0, 809⟩, ⟨0, 0⟩, ⟨0, 1634⟩, ⟨0, 589⟩], ⟨0, 2251500⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨52, 0⟩, ⟨273, 0⟩, ⟨245, 0⟩, ⟨301, 0⟩], ⟨522600, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨825, 0⟩, ⟨653, 0⟩, ⟨0, 0⟩, ⟨0, 172⟩, ⟨0, 62⟩], ⟨683700, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 825⟩, ⟨0, 1169⟩, ⟨0, 1650⟩, ⟨0, 3644⟩, ⟨0, 2599⟩], ⟨0, 5869500⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨1650, 0⟩, ⟨1306, 0⟩, ⟨825, 0⟩, ⟨0, 1169⟩, ⟨0, 124⟩], ⟨1367400, 0⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 16, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [17, 18, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [18, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [7, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21], [19, 20, 20, 20, 20, 20, 20, 21, 21, 21], [20, 20, 20, 20, 20, 20, 21, 21, 21], [22, 7, 7, 13, 13, 23, 23, 23], [7, 7, 13, 13, 23, 23, 23], [24, 25, 25, 23, 23, 23], [25, 25, 23, 23, 23], [14, 23, 23, 23], [23, 23, 23], [26, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨18, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147366402200871355502093321334420584501885272064⟩

theorem w150D6Packet0101_misc : w150D6Packet0101Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0101_vertices01 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0101_vertices02 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0101_vertices03 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0101_vertices04 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0101_vertices05 : sliceAll w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0101_vertices_all : sliceLedger w150D6Packet0101Packet.geometry.vertices (fastVertexTest w150D6Packet0101Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_vertices01, w150D6Packet0101_vertices02, w150D6Packet0101_vertices03, w150D6Packet0101_vertices04, w150D6Packet0101_vertices05] <;> decide

theorem w150D6Packet0101_vertices_all_standard : sliceLedger w150D6Packet0101Packet.geometry.vertices (w150D6Packet0101Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0101_vertices_all

theorem w150D6Packet0101_planes01 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes02 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes03 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes04 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes05 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes06 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes07 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes08 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes09 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0101_planes10 : sliceAll w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0101_planes_all : sliceLedger w150D6Packet0101Packet.geometry.planes (fun G => G.check w150D6Packet0101Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_planes01, w150D6Packet0101_planes02, w150D6Packet0101_planes03, w150D6Packet0101_planes04, w150D6Packet0101_planes05, w150D6Packet0101_planes06, w150D6Packet0101_planes07, w150D6Packet0101_planes08, w150D6Packet0101_planes09, w150D6Packet0101_planes10] <;> decide

theorem w150D6Packet0101_pairs01 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs02 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs03 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs04 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs05 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs06 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs07 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs08 : sliceAll (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0101_pairs_all : sliceLedger (List.range w150D6Packet0101Packet.geometry.faces.length) w150D6Packet0101Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_pairs01, w150D6Packet0101_pairs02, w150D6Packet0101_pairs03, w150D6Packet0101_pairs04, w150D6Packet0101_pairs05, w150D6Packet0101_pairs06, w150D6Packet0101_pairs07, w150D6Packet0101_pairs08] <;> decide

theorem w150D6Packet0101_volumes01 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes02 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes03 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes04 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes05 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes06 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes07 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes08 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes09 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes10 : sliceAll (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0101_volumes_all : sliceLedger (List.finRange w150D6Packet0101Packet.masses.length) (w150D6Packet0101Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0101_volumes01, w150D6Packet0101_volumes02, w150D6Packet0101_volumes03, w150D6Packet0101_volumes04, w150D6Packet0101_volumes05, w150D6Packet0101_volumes06, w150D6Packet0101_volumes07, w150D6Packet0101_volumes08, w150D6Packet0101_volumes09, w150D6Packet0101_volumes10] <;> decide

def w150D6Packet0101 : List (ChamberPacket 5) := [w150D6Packet0101Packet]

theorem w150D6Packet0101_checked : w150D6Packet0101.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0101_misc w150D6Packet0101_vertices_all_standard w150D6Packet0101_planes_all w150D6Packet0101_pairs_all w150D6Packet0101_volumes_all, rfl⟩

theorem w150D6Packet0101_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0101) 32651735040000000000000 24989465600 = true := by decide +kernel


end Goldbach.DS7.Finite
