import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part030
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0128Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10006, 11650, 12004, 12121, 12641, 17178], 21⟩, [⟨![912, 1179, 1179, 1179, 1179, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 561, 561, 561, 561, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 12, 13], ![0, 14, 1, 3, 4, 5], ![0, 14, 1, 3, 6, 5], ![0, 14, 1, 8, 6, 5], ![0, 14, 15, 1, 3, 6], ![0, 14, 15, 1, 8, 6], ![0, 14, 15, 16, 1, 8], ![0, 14, 10, 1, 8, 5], ![0, 14, 10, 1, 4, 5], ![0, 14, 10, 17, 8, 5], ![0, 14, 10, 12, 1, 8], ![0, 14, 10, 12, 17, 8], ![0, 14, 10, 12, 13, 1], ![0, 14, 10, 11, 12, 13], ![0, 18, 8, 7, 6, 5], ![0, 18, 19, 14, 15, 16], ![0, 18, 14, 8, 6, 5], ![0, 18, 14, 17, 8, 5], ![0, 18, 14, 15, 8, 6], ![0, 18, 14, 15, 16, 8]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨42210, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨80316, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 97⟩, ⟨0, 97⟩, ⟨0, 97⟩], ⟨0, 193500⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 18], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨14292, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨123, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨123, 0⟩], ⟨211716, 0⟩⟩, [4], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨105, 0⟩, ⟨95, 0⟩, ⟨75, 0⟩, ⟨71, 0⟩, ⟨99, 0⟩], ⟨248310, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [5, 6, 8], [7, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49662, 0⟩⟩, [5, 6, 7, 20], [8, 9, 10, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [5, 6, 7, 20], [11, 12, 13, 14, 15, 16, 21]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 72⟩, ⟨0, 72⟩], ⟨0, 99324⟩⟩, [5, 6, 7], [17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [8, 9, 22], [10, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49662⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 49662⟩⟩, [8, 9, 10], [17]⟩,
      ⟨⟨![⟨210, 0⟩, ⟨0, 1445⟩, ⟨1785, 0⟩, ⟨578, 0⟩, ⟨0, 238⟩], ⟨496620, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 210⟩, ⟨1445, 0⟩, ⟨0, 459⟩, ⟨0, 1904⟩, ⟨238, 0⟩], ⟨0, 496620⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [11, 12, 13, 14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 383⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨0, 99324⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨168, 0⟩, ⟨0, 1156⟩, ⟨5627, 0⟩, ⟨0, 5355⟩, ⟨1428, 0⟩], ⟨397296, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨289, 0⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨289, 0⟩, ⟨0, 383⟩, ⟨315, 0⟩, ⟨0, 357⟩], ⟨0, 99324⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 30⟩], ⟨0, 61164⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 34⟩], ⟨0, 99324⟩⟩, [19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49662, 0⟩⟩, [21], [22, 23]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 13, 13], [9, 14, 15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [14, 15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [15, 15, 15, 15, 15, 15, 16, 13, 13, 13, 13, 13, 13], [17, 18, 19, 19, 19, 20, 13, 13, 13, 13, 13, 13], [18, 19, 19, 19, 20, 13, 13, 13, 13, 13, 13], [21, 21, 21, 20, 13, 13, 13, 13, 13, 13], [22, 23, 20, 13, 13, 13, 13, 13, 13], [24, 20, 13, 13, 13, 13, 13, 13], [20, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [25, 4, 4, 4, 4], [26, 26, 26, 26], [11, 10, 10], [27, 27], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0177 w150MassD6Chunk0177_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0178 w150MassD6Chunk0178_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236997421122116271801976189297989900404438280670133048311808⟩

theorem w150D6Packet0128_misc : w150D6Packet0128Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0128_vertices01 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0128_vertices02 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0128_vertices03 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0128_vertices04 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0128_vertices05 : sliceAll w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0128_vertices_all : sliceLedger w150D6Packet0128Packet.geometry.vertices (fastVertexTest w150D6Packet0128Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_vertices01, w150D6Packet0128_vertices02, w150D6Packet0128_vertices03, w150D6Packet0128_vertices04, w150D6Packet0128_vertices05] <;> decide

theorem w150D6Packet0128_vertices_all_standard : sliceLedger w150D6Packet0128Packet.geometry.vertices (w150D6Packet0128Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0128_vertices_all

theorem w150D6Packet0128_planes01 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes02 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes03 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes04 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes05 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes06 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes07 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes08 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes09 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0128_planes10 : sliceAll w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0128_planes_all : sliceLedger w150D6Packet0128Packet.geometry.planes (fun G => G.check w150D6Packet0128Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_planes01, w150D6Packet0128_planes02, w150D6Packet0128_planes03, w150D6Packet0128_planes04, w150D6Packet0128_planes05, w150D6Packet0128_planes06, w150D6Packet0128_planes07, w150D6Packet0128_planes08, w150D6Packet0128_planes09, w150D6Packet0128_planes10] <;> decide

theorem w150D6Packet0128_pairs01 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs02 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs03 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs04 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs05 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs06 : sliceAll (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0128_pairs_all : sliceLedger (List.range w150D6Packet0128Packet.geometry.faces.length) w150D6Packet0128Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_pairs01, w150D6Packet0128_pairs02, w150D6Packet0128_pairs03, w150D6Packet0128_pairs04, w150D6Packet0128_pairs05, w150D6Packet0128_pairs06] <;> decide

theorem w150D6Packet0128_volumes01 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes02 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes03 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes04 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes05 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes06 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes07 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes08 : sliceAll (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0128_volumes_all : sliceLedger (List.finRange w150D6Packet0128Packet.masses.length) (w150D6Packet0128Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0128_volumes01, w150D6Packet0128_volumes02, w150D6Packet0128_volumes03, w150D6Packet0128_volumes04, w150D6Packet0128_volumes05, w150D6Packet0128_volumes06, w150D6Packet0128_volumes07, w150D6Packet0128_volumes08] <;> decide

def w150D6Packet0128 : List (ChamberPacket 5) := [w150D6Packet0128Packet]

theorem w150D6Packet0128_checked : w150D6Packet0128.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0128_misc w150D6Packet0128_vertices_all_standard w150D6Packet0128_planes_all w150D6Packet0128_pairs_all w150D6Packet0128_volumes_all, rfl⟩

theorem w150D6Packet0128_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0128) 32651735040000000000000 1607366025000 = true := by decide +kernel


end Goldbach.DS7.Finite
