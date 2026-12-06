import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part138
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0486Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8472, 9294, 10842, 11952, 12024, 12216], 18⟩, [⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![456, 562, 562, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 4, 5, 8, 9], ![0, 1, 4, 5, 6, 8], ![0, 1, 4, 10, 11, 9], ![0, 1, 4, 10, 8, 9], ![0, 1, 4, 7, 6, 8], ![0, 1, 4, 7, 10, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 4, 5, 9], ![0, 1, 12, 4, 11, 9], ![0, 13, 1, 10, 11, 9], ![0, 13, 1, 10, 8, 9], ![0, 13, 1, 12, 11, 9], ![0, 13, 14, 1, 8, 9], ![0, 13, 14, 1, 12, 9], ![0, 13, 14, 15, 8, 9], ![0, 16, 17, 5, 8, 9], ![0, 16, 17, 5, 6, 8], ![0, 16, 17, 15, 8, 9], ![0, 16, 14, 1, 8, 9], ![0, 16, 14, 1, 12, 9], ![0, 16, 14, 15, 8, 9], ![0, 16, 1, 2, 3, 5], ![0, 16, 1, 2, 5, 6], ![0, 16, 1, 5, 8, 9], ![0, 16, 1, 5, 6, 8], ![0, 16, 1, 12, 3, 5], ![0, 16, 1, 12, 5, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 39036⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [0, 1, 2, 24, 25], [9, 10, 11, 28, 29]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨63000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [1, 3, 4], [2, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨55092, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [3, 4, 10], [5, 6, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 6, 7, 8, 12, 13], [9, 10, 11, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩, ⟨0, 22⟩, ⟨30, 0⟩], ⟨51036, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨51036, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 43⟩], ⟨0, 39036⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨8772, 0⟩⟩, [12, 24], [13, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩], ⟨23520, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 8772⟩⟩, [15, 21, 26, 27], [16, 22, 28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨5424, 0⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨47, 0⟩, ⟨0, 35⟩], ⟨7500, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 5424⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 89976⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨49, 0⟩, ⟨245, 0⟩], ⟨252384, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩, ⟨0, 10⟩], ⟨41604, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨85, 0⟩], ⟨89976, 0⟩⟩, [28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 7, 5, 5, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 5, 5, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 8, 4, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [8, 4, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [4, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20], [18, 19, 19, 19, 20, 20, 20, 20, 20, 20], [19, 19, 19, 20, 20, 20, 20, 20, 20], [15, 16, 21, 21, 21, 21, 21, 21], [16, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21], [13, 22, 22, 2, 2], [22, 22, 2, 2], [23, 15, 15], [15, 15], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0826 w150MassD6Chunk0826_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0827 w150MassD6Chunk0827_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨2, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215168756125142234838767085321082903194422014308775519779291136⟩

theorem w150D6Packet0486_misc : w150D6Packet0486Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0486_vertices01 : sliceAll w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0486_vertices02 : sliceAll w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0486_vertices03 : sliceAll w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0486_vertices04 : sliceAll w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0486_vertices05 : sliceAll w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0486_vertices_all : sliceLedger w150D6Packet0486Packet.geometry.vertices (fastVertexTest w150D6Packet0486Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0486_vertices01, w150D6Packet0486_vertices02, w150D6Packet0486_vertices03, w150D6Packet0486_vertices04, w150D6Packet0486_vertices05] <;> decide

theorem w150D6Packet0486_vertices_all_standard : sliceLedger w150D6Packet0486Packet.geometry.vertices (w150D6Packet0486Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0486_vertices_all

theorem w150D6Packet0486_planes01 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes02 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes03 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes04 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes05 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes06 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes07 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes08 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0486_planes09 : sliceAll w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0486_planes_all : sliceLedger w150D6Packet0486Packet.geometry.planes (fun G => G.check w150D6Packet0486Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0486_planes01, w150D6Packet0486_planes02, w150D6Packet0486_planes03, w150D6Packet0486_planes04, w150D6Packet0486_planes05, w150D6Packet0486_planes06, w150D6Packet0486_planes07, w150D6Packet0486_planes08, w150D6Packet0486_planes09] <;> decide

theorem w150D6Packet0486_pairs01 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs02 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs03 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs04 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs05 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs06 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs07 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs08 : sliceAll (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0486_pairs_all : sliceLedger (List.range w150D6Packet0486Packet.geometry.faces.length) w150D6Packet0486Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0486_pairs01, w150D6Packet0486_pairs02, w150D6Packet0486_pairs03, w150D6Packet0486_pairs04, w150D6Packet0486_pairs05, w150D6Packet0486_pairs06, w150D6Packet0486_pairs07, w150D6Packet0486_pairs08] <;> decide

theorem w150D6Packet0486_volumes01 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes02 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes03 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes04 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes05 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes06 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes07 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes08 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes09 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes10 : sliceAll (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0486_volumes_all : sliceLedger (List.finRange w150D6Packet0486Packet.masses.length) (w150D6Packet0486Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0486_volumes01, w150D6Packet0486_volumes02, w150D6Packet0486_volumes03, w150D6Packet0486_volumes04, w150D6Packet0486_volumes05, w150D6Packet0486_volumes06, w150D6Packet0486_volumes07, w150D6Packet0486_volumes08, w150D6Packet0486_volumes09, w150D6Packet0486_volumes10] <;> decide

def w150D6Packet0486 : List (ChamberPacket 5) := [w150D6Packet0486Packet]

theorem w150D6Packet0486_checked : w150D6Packet0486.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0486_misc w150D6Packet0486_vertices_all_standard w150D6Packet0486_planes_all w150D6Packet0486_pairs_all w150D6Packet0486_volumes_all, rfl⟩

theorem w150D6Packet0486_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0486) 32651735040000000000000 10699776000 = true := by decide +kernel


end Goldbach.DS7.Finite
