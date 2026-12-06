import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0310Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9236, 9292, 10908, 11100, 12120, 12144], 18⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 4, 5, 10], ![0, 1, 8, 4, 11, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 12, 11, 10], ![0, 13, 14, 9, 7, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 8, 6, 4, 5], ![0, 13, 8, 6, 7, 5], ![0, 13, 8, 9, 7, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 4, 5, 10], ![0, 13, 8, 4, 11, 10], ![0, 13, 16, 8, 9, 10], ![0, 13, 16, 8, 11, 10], ![0, 13, 16, 15, 9, 10], ![0, 17, 1, 8, 9, 10], ![0, 17, 1, 8, 11, 10], ![0, 17, 1, 12, 11, 10], ![0, 17, 16, 8, 9, 10], ![0, 17, 16, 8, 11, 10], ![0, 17, 16, 15, 9, 10]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 105696⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7200⟩⟩, [1, 3, 15], [2, 4, 16]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 77⟩], ⟨0, 137280⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨63840, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [3, 4, 5, 6, 7, 8, 24, 25], [9, 10, 11, 26]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨26, 0⟩], ⟨49440, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [5, 6, 17, 18, 21, 24, 27], [7, 8, 19, 20, 22, 25, 28]⟩,
      ⟨⟨![⟨71, 0⟩, ⟨135, 0⟩, ⟨90, 0⟩, ⟨120, 0⟩, ⟨206, 0⟩], ⟨373440, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨42, 0⟩, ⟨28, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨136944, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨42, 0⟩, ⟨28, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩], ⟨106704, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨115356, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨0, 143⟩, ⟨0, 141⟩, ⟨0, 94⟩, ⟨0, 188⟩], ⟨0, 393084⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨84, 0⟩, ⟨39, 0⟩, ⟨86, 0⟩, ⟨172, 0⟩], ⟨254916, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [21, 22, 27, 28], [23, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18], [5, 19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 21, 21, 21, 18, 18, 18, 18, 18, 18], [22, 10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 10, 21, 21, 21, 18, 18, 18, 18, 18, 18], [23, 21, 21, 21, 18, 18, 18, 18, 18, 18], [21, 21, 21, 18, 18, 18, 18, 18, 18], [10, 24, 18, 18, 18, 18, 18, 18], [24, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [10, 8, 3, 3, 3], [8, 3, 3, 3], [3, 3, 3], [10, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0512 w150MassD6Chunk0512_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0513 w150MassD6Chunk0513_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937986593539217476953624218573517868827262725390336⟩

theorem w150D6Packet0310_misc : w150D6Packet0310Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0310_vertices01 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0310_vertices02 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0310_vertices03 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0310_vertices04 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0310_vertices05 : sliceAll w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0310_vertices_all : sliceLedger w150D6Packet0310Packet.geometry.vertices (fastVertexTest w150D6Packet0310Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_vertices01, w150D6Packet0310_vertices02, w150D6Packet0310_vertices03, w150D6Packet0310_vertices04, w150D6Packet0310_vertices05] <;> decide

theorem w150D6Packet0310_vertices_all_standard : sliceLedger w150D6Packet0310Packet.geometry.vertices (w150D6Packet0310Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0310_vertices_all

theorem w150D6Packet0310_planes01 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes02 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes03 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes04 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes05 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes06 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes07 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes08 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0310_planes09 : sliceAll w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0310_planes_all : sliceLedger w150D6Packet0310Packet.geometry.planes (fun G => G.check w150D6Packet0310Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_planes01, w150D6Packet0310_planes02, w150D6Packet0310_planes03, w150D6Packet0310_planes04, w150D6Packet0310_planes05, w150D6Packet0310_planes06, w150D6Packet0310_planes07, w150D6Packet0310_planes08, w150D6Packet0310_planes09] <;> decide

theorem w150D6Packet0310_pairs01 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs02 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs03 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs04 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs05 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs06 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs07 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs08 : sliceAll (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0310_pairs_all : sliceLedger (List.range w150D6Packet0310Packet.geometry.faces.length) w150D6Packet0310Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_pairs01, w150D6Packet0310_pairs02, w150D6Packet0310_pairs03, w150D6Packet0310_pairs04, w150D6Packet0310_pairs05, w150D6Packet0310_pairs06, w150D6Packet0310_pairs07, w150D6Packet0310_pairs08] <;> decide

theorem w150D6Packet0310_volumes01 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes02 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes03 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes04 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes05 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes06 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes07 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes08 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes09 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes10 : sliceAll (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0310_volumes_all : sliceLedger (List.finRange w150D6Packet0310Packet.masses.length) (w150D6Packet0310Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0310_volumes01, w150D6Packet0310_volumes02, w150D6Packet0310_volumes03, w150D6Packet0310_volumes04, w150D6Packet0310_volumes05, w150D6Packet0310_volumes06, w150D6Packet0310_volumes07, w150D6Packet0310_volumes08, w150D6Packet0310_volumes09, w150D6Packet0310_volumes10] <;> decide

def w150D6Packet0310 : List (ChamberPacket 5) := [w150D6Packet0310Packet]

theorem w150D6Packet0310_checked : w150D6Packet0310.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0310_misc w150D6Packet0310_vertices_all_standard w150D6Packet0310_planes_all w150D6Packet0310_pairs_all w150D6Packet0310_volumes_all, rfl⟩

theorem w150D6Packet0310_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0310) 32651735040000000000000 1643673600 = true := by decide +kernel


end Goldbach.DS7.Finite
