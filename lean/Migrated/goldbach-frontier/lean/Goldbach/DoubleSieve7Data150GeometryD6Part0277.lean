import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part075
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0277Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10166, 10634, 10868, 11116, 13320, 15896], 20⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 9, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 9, 5], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 9, 4, 5], ![0, 13, 1, 9, 10, 4], ![0, 13, 1, 12, 7, 5], ![0, 13, 1, 12, 9, 5], ![0, 13, 14, 9, 4, 5], ![0, 13, 14, 9, 10, 4], ![0, 13, 14, 15, 4, 5], ![0, 13, 16, 2, 4, 5], ![0, 13, 16, 2, 7, 5], ![0, 13, 16, 15, 4, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 6, 7, 5], ![0, 17, 16, 2, 4, 5], ![0, 17, 16, 2, 7, 5], ![0, 17, 16, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 19⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 3, 12, 21, 24, 27], [1, 4, 13, 22, 25, 28]⟩,
      ⟨⟨![⟨299, 0⟩, ⟨415, 0⟩, ⟨357, 0⟩, ⟨493, 0⟩, ⟨0, 0⟩], ⟨842214, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 194⟩, ⟨0, 136⟩, ⟨0, 0⟩, ⟨0, 493⟩], ⟨0, 545088⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨0, 29⟩], ⟨17478, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [3, 4, 12, 13], [5, 6, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 23⟩], ⟨0, 15180⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 68⟩], ⟨0, 44880⟩⟩, [5, 14], [6, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [5, 6, 14, 15], [7, 8, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [7, 10, 16], [8, 11, 17]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨33318, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6948, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3474⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [6, 6, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [9, 10, 10, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [10, 10, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [11, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 15, 18, 18, 18, 16, 16, 16, 16, 16, 16], [15, 18, 18, 18, 16, 16, 16, 16, 16, 16], [18, 18, 18, 16, 16, 16, 16, 16, 16], [0, 19, 16, 16, 16, 16, 16, 16], [19, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [0, 20, 21, 21, 21], [20, 21, 21, 21], [21, 21, 21], [0, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0450 w150MassD6Chunk0450_checked ⟨17, by decide⟩],
    161390602950985728260060282036149901347744549230967744877635645741743140744677600820388961791596636233510423781772886016⟩

theorem w150D6Packet0277_misc : w150D6Packet0277Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0277_vertices01 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0277_vertices02 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0277_vertices03 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0277_vertices04 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0277_vertices05 : sliceAll w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0277_vertices_all : sliceLedger w150D6Packet0277Packet.geometry.vertices (fastVertexTest w150D6Packet0277Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_vertices01, w150D6Packet0277_vertices02, w150D6Packet0277_vertices03, w150D6Packet0277_vertices04, w150D6Packet0277_vertices05] <;> decide

theorem w150D6Packet0277_vertices_all_standard : sliceLedger w150D6Packet0277Packet.geometry.vertices (w150D6Packet0277Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0277_vertices_all

theorem w150D6Packet0277_planes01 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes02 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes03 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes04 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes05 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes06 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes07 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0277_planes08 : sliceAll w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 21 1 = true := by
  decide +kernel

theorem w150D6Packet0277_planes_all : sliceLedger w150D6Packet0277Packet.geometry.planes (fun G => G.check w150D6Packet0277Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_planes01, w150D6Packet0277_planes02, w150D6Packet0277_planes03, w150D6Packet0277_planes04, w150D6Packet0277_planes05, w150D6Packet0277_planes06, w150D6Packet0277_planes07, w150D6Packet0277_planes08] <;> decide

theorem w150D6Packet0277_pairs01 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs02 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs03 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs04 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs05 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs06 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs07 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs08 : sliceAll (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0277_pairs_all : sliceLedger (List.range w150D6Packet0277Packet.geometry.faces.length) w150D6Packet0277Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_pairs01, w150D6Packet0277_pairs02, w150D6Packet0277_pairs03, w150D6Packet0277_pairs04, w150D6Packet0277_pairs05, w150D6Packet0277_pairs06, w150D6Packet0277_pairs07, w150D6Packet0277_pairs08] <;> decide

theorem w150D6Packet0277_volumes01 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes02 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes03 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes04 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes05 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes06 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes07 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes08 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes09 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes10 : sliceAll (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0277_volumes_all : sliceLedger (List.finRange w150D6Packet0277Packet.masses.length) (w150D6Packet0277Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0277_volumes01, w150D6Packet0277_volumes02, w150D6Packet0277_volumes03, w150D6Packet0277_volumes04, w150D6Packet0277_volumes05, w150D6Packet0277_volumes06, w150D6Packet0277_volumes07, w150D6Packet0277_volumes08, w150D6Packet0277_volumes09, w150D6Packet0277_volumes10] <;> decide

def w150D6Packet0277 : List (ChamberPacket 5) := [w150D6Packet0277Packet]

theorem w150D6Packet0277_checked : w150D6Packet0277.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0277_misc w150D6Packet0277_vertices_all_standard w150D6Packet0277_planes_all w150D6Packet0277_pairs_all w150D6Packet0277_volumes_all, rfl⟩

theorem w150D6Packet0277_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0277) 32651735040000000000000 160099383600 = true := by decide +kernel


end Goldbach.DS7.Finite
