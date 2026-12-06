import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part022
import Goldbach.DoubleSieve7Data150MassD6Part023
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0094Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11442, 12134, 13174, 13521, 14009, 14920], 22⟩, [⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 6, 8, 5], ![0, 1, 3, 7, 6, 8], ![0, 1, 3, 7, 9, 8], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 3, 7, 6], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 3, 6, 5], ![0, 10, 11, 3, 7, 6], ![0, 10, 11, 14, 6, 5], ![0, 10, 11, 14, 13, 5], ![0, 10, 11, 15, 7, 6], ![0, 10, 11, 15, 14, 6], ![0, 11, 3, 6, 8, 5], ![0, 11, 3, 7, 6, 8], ![0, 11, 3, 7, 9, 8], ![0, 11, 15, 7, 6, 8], ![0, 11, 15, 7, 9, 8], ![0, 11, 15, 16, 9, 8], ![0, 11, 15, 16, 17, 8], ![0, 11, 15, 14, 6, 8], ![0, 11, 15, 14, 17, 8], ![0, 11, 14, 6, 8, 5], ![0, 11, 14, 17, 8, 5], ![0, 11, 14, 17, 13, 5]], [
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨124020, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨127980, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨0, 17⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [1, 3, 7], [2, 4, 5, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 9540⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨169812, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 38556⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [10, 23], [11, 24]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨0, 47⟩, ⟨117, 0⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨31068, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨151956, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨2489, 0⟩, ⟨2177, 0⟩, ⟨2145, 0⟩, ⟨2301, 0⟩, ⟨2301, 0⟩], ⟨6658380, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 78⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 17712⟩⟩, [14, 28], [15, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨36276, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨78, 0⟩], ⟨276372, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [18, 19, 20], [27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨2, 0⟩], ⟨40236, 0⟩⟩, [19, 21], [20, 22]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨133, 0⟩], ⟨312672, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨14, 0⟩, ⟨0, 39⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 51036⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨119, 0⟩, ⟨78, 0⟩, ⟨78, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨301872, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨210360, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20], [21, 19, 19, 19, 19, 19, 19, 20, 20, 20], [19, 19, 19, 19, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 24, 24, 24], [22, 22, 23, 23, 24, 24, 24], [11, 25, 25, 24, 24, 24], [25, 25, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 27], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0130 w150MassD6Chunk0130_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0131 w150MassD6Chunk0131_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0132 w150MassD6Chunk0132_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897693259968388038739549259833394893872926031872⟩

theorem w150D6Packet0094_misc : w150D6Packet0094Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0094_vertices01 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0094_vertices02 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0094_vertices03 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0094_vertices04 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0094_vertices05 : sliceAll w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0094_vertices_all : sliceLedger w150D6Packet0094Packet.geometry.vertices (fastVertexTest w150D6Packet0094Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_vertices01, w150D6Packet0094_vertices02, w150D6Packet0094_vertices03, w150D6Packet0094_vertices04, w150D6Packet0094_vertices05] <;> decide

theorem w150D6Packet0094_vertices_all_standard : sliceLedger w150D6Packet0094Packet.geometry.vertices (w150D6Packet0094Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0094_vertices_all

theorem w150D6Packet0094_planes01 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes02 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes03 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes04 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes05 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes06 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes07 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes08 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes09 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0094_planes10 : sliceAll w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0094_planes_all : sliceLedger w150D6Packet0094Packet.geometry.planes (fun G => G.check w150D6Packet0094Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_planes01, w150D6Packet0094_planes02, w150D6Packet0094_planes03, w150D6Packet0094_planes04, w150D6Packet0094_planes05, w150D6Packet0094_planes06, w150D6Packet0094_planes07, w150D6Packet0094_planes08, w150D6Packet0094_planes09, w150D6Packet0094_planes10] <;> decide

theorem w150D6Packet0094_pairs01 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs02 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs03 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs04 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs05 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs06 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs07 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs08 : sliceAll (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0094_pairs_all : sliceLedger (List.range w150D6Packet0094Packet.geometry.faces.length) w150D6Packet0094Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_pairs01, w150D6Packet0094_pairs02, w150D6Packet0094_pairs03, w150D6Packet0094_pairs04, w150D6Packet0094_pairs05, w150D6Packet0094_pairs06, w150D6Packet0094_pairs07, w150D6Packet0094_pairs08] <;> decide

theorem w150D6Packet0094_volumes01 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes02 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes03 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes04 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes05 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes06 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes07 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes08 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes09 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes10 : sliceAll (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0094_volumes_all : sliceLedger (List.finRange w150D6Packet0094Packet.masses.length) (w150D6Packet0094Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0094_volumes01, w150D6Packet0094_volumes02, w150D6Packet0094_volumes03, w150D6Packet0094_volumes04, w150D6Packet0094_volumes05, w150D6Packet0094_volumes06, w150D6Packet0094_volumes07, w150D6Packet0094_volumes08, w150D6Packet0094_volumes09, w150D6Packet0094_volumes10] <;> decide

def w150D6Packet0094 : List (ChamberPacket 5) := [w150D6Packet0094Packet]

theorem w150D6Packet0094_checked : w150D6Packet0094.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0094_misc w150D6Packet0094_vertices_all_standard w150D6Packet0094_planes_all w150D6Packet0094_pairs_all w150D6Packet0094_volumes_all, rfl⟩

theorem w150D6Packet0094_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0094) 32651735040000000000000 114669619200 = true := by decide +kernel


end Goldbach.DS7.Finite
