import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part100
import Goldbach.DoubleSieve7Data150MassD6Part101
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0341Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8814, 9600, 10716, 11322, 12132, 12216], 18⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 4], ![0, 1, 3, 10, 11, 8], ![0, 1, 3, 10, 8, 9], ![0, 1, 3, 11, 6, 5], ![0, 1, 3, 11, 8, 5], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 1, 12, 11, 8, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 7, 6], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 12, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 7, 6], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 7, 6], ![0, 16, 1, 3, 10, 11], ![0, 16, 1, 3, 11, 6], ![0, 16, 1, 12, 7, 6], ![0, 16, 1, 12, 11, 6]], [
      ⟨⟨![⟨48, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨49, 0⟩], ⟨0, 19704⟩⟩, [0, 1, 2, 24, 25], [3, 4, 5, 6, 7, 8, 26, 27]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [0, 1, 2, 18, 24, 25], [9, 10, 11, 19, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨49, 0⟩], ⟨0, 74388⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1176, 0⟩, ⟨1127, 0⟩, ⟨1225, 0⟩, ⟨1080, 0⟩, ⟨1176, 0⟩], ⟨3375264, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨140636, 0⟩⟩, [3, 4, 5, 6, 7, 8, 26, 27], [9, 10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨0, 47⟩], ⟨0, 139284⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨0, 49⟩], ⟨74388, 0⟩⟩, [5, 6, 26], [7, 8, 27]⟩,
      ⟨⟨![⟨0, 2352⟩, ⟨0, 4459⟩, ⟨0, 4655⟩, ⟨0, 1980⟩, ⟨0, 147⟩], ⟨0, 7637208⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨0, 29576⟩⟩, [9, 28], [10, 11, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨0, 29576⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨22, 0⟩, ⟨24, 0⟩], ⟨68856, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨44304, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨33816, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨22152, 0⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 33816⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 89064⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [3, 4, 20, 20, 20, 21, 21, 21, 21, 21, 21], [4, 20, 20, 20, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21], [16, 19, 22, 22, 22, 22, 22, 22], [19, 22, 22, 22, 22, 22, 22], [22, 22, 22, 22, 22, 22], [1, 2, 2, 3, 3], [2, 2, 3, 3], [11, 9, 9], [9, 9], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0600 w150MassD6Chunk0600_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0601 w150MassD6Chunk0601_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881066771668033057559858803140878596907697548661096448⟩

theorem w150D6Packet0341_misc : w150D6Packet0341Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0341_vertices01 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0341_vertices02 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0341_vertices03 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0341_vertices04 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0341_vertices05 : sliceAll w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0341_vertices_all : sliceLedger w150D6Packet0341Packet.geometry.vertices (fastVertexTest w150D6Packet0341Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_vertices01, w150D6Packet0341_vertices02, w150D6Packet0341_vertices03, w150D6Packet0341_vertices04, w150D6Packet0341_vertices05] <;> decide

theorem w150D6Packet0341_vertices_all_standard : sliceLedger w150D6Packet0341Packet.geometry.vertices (w150D6Packet0341Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0341_vertices_all

theorem w150D6Packet0341_planes01 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes02 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes03 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes04 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes05 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes06 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes07 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0341_planes08 : sliceAll w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0341_planes_all : sliceLedger w150D6Packet0341Packet.geometry.planes (fun G => G.check w150D6Packet0341Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_planes01, w150D6Packet0341_planes02, w150D6Packet0341_planes03, w150D6Packet0341_planes04, w150D6Packet0341_planes05, w150D6Packet0341_planes06, w150D6Packet0341_planes07, w150D6Packet0341_planes08] <;> decide

theorem w150D6Packet0341_pairs01 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs02 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs03 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs04 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs05 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs06 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs07 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs08 : sliceAll (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0341_pairs_all : sliceLedger (List.range w150D6Packet0341Packet.geometry.faces.length) w150D6Packet0341Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_pairs01, w150D6Packet0341_pairs02, w150D6Packet0341_pairs03, w150D6Packet0341_pairs04, w150D6Packet0341_pairs05, w150D6Packet0341_pairs06, w150D6Packet0341_pairs07, w150D6Packet0341_pairs08] <;> decide

theorem w150D6Packet0341_volumes01 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes02 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes03 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes04 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes05 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes06 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes07 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes08 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes09 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes10 : sliceAll (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0341_volumes_all : sliceLedger (List.finRange w150D6Packet0341Packet.masses.length) (w150D6Packet0341Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0341_volumes01, w150D6Packet0341_volumes02, w150D6Packet0341_volumes03, w150D6Packet0341_volumes04, w150D6Packet0341_volumes05, w150D6Packet0341_volumes06, w150D6Packet0341_volumes07, w150D6Packet0341_volumes08, w150D6Packet0341_volumes09, w150D6Packet0341_volumes10] <;> decide

def w150D6Packet0341 : List (ChamberPacket 5) := [w150D6Packet0341Packet]

theorem w150D6Packet0341_checked : w150D6Packet0341.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0341_misc w150D6Packet0341_vertices_all_standard w150D6Packet0341_planes_all w150D6Packet0341_pairs_all w150D6Packet0341_volumes_all, rfl⟩

theorem w150D6Packet0341_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0341) 32651735040000000000000 29901312000 = true := by decide +kernel


end Goldbach.DS7.Finite
