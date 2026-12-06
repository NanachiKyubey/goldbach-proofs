import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part031
import Goldbach.DoubleSieve7Data150MassD6Part032
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0132Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10393, 10615, 10783, 11085, 12571, 16553], 20⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 9], ![0, 1, 10, 2, 4, 5], ![0, 1, 10, 4, 11, 12], ![0, 1, 10, 4, 5, 12], ![0, 1, 10, 6, 7, 9], ![0, 1, 10, 7, 11, 12], ![0, 1, 10, 7, 9, 13], ![0, 1, 10, 7, 12, 13], ![0, 14, 2, 3, 4, 5], ![0, 14, 1, 3, 4, 5], ![0, 14, 1, 4, 11, 12], ![0, 14, 1, 4, 5, 12], ![0, 14, 15, 1, 11, 12], ![0, 16, 1, 7, 11, 12], ![0, 16, 1, 7, 9, 13], ![0, 16, 1, 7, 12, 13], ![0, 16, 1, 7, 8, 9], ![0, 16, 15, 1, 11, 12], ![0, 16, 17, 1, 9, 13], ![0, 16, 17, 1, 8, 9], ![0, 16, 17, 18, 9, 13]], [
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩], ⟨55758, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 364⟩, ⟨0, 1234⟩, ⟨0, 799⟩, ⟨493, 0⟩, ⟨493, 0⟩], ⟨0, 699924⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 29⟩, ⟨0, 29⟩], ⟨41172, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨54096, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨31, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨34, 0⟩, ⟨63, 0⟩], ⟨41580, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [3, 4], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 34⟩, ⟨29, 0⟩, ⟨5, 0⟩, ⟨34, 0⟩], ⟨22440, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 21⟩], ⟨63684, 0⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩], ⟨77508, 0⟩⟩, [9], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨468, 0⟩, ⟨110, 0⟩, ⟨935, 0⟩, ⟨935, 0⟩, ⟨0, 357⟩], ⟨1082628, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨156, 0⟩, ⟨275, 0⟩, ⟨330, 0⟩, ⟨55, 0⟩, ⟨0, 119⟩], ⟨360876, 0⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨26, 0⟩], ⟨90396, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 468⟩, ⟨0, 825⟩, ⟨0, 220⟩, ⟨0, 935⟩, ⟨357, 0⟩], ⟨0, 1082628⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨42, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨8, 0⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 34⟩], ⟨0, 95676⟩⟩, [14, 15, 16, 17], [18]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [14, 15, 16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [19, 20], [21]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 8, 8, 8, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 11, 11, 11, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 11, 11, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 12, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [13, 14, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [15, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 19, 20, 20, 20, 20, 20, 20, 20, 20], [21, 19, 20, 20, 20, 20, 20, 20, 20, 20], [19, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 24, 25, 26, 26, 26], [27, 24, 25, 26, 26, 26], [24, 25, 26, 26, 26], [25, 26, 26, 26], [28, 28, 28], [29, 30], [30], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0187 w150MassD6Chunk0187_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0188 w150MassD6Chunk0188_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438809275999131979661328221341180638960649128028053841117184⟩

theorem w150D6Packet0132_misc : w150D6Packet0132Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0132_vertices01 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0132_vertices02 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0132_vertices03 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0132_vertices04 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0132_vertices05 : sliceAll w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0132_vertices_all : sliceLedger w150D6Packet0132Packet.geometry.vertices (fastVertexTest w150D6Packet0132Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_vertices01, w150D6Packet0132_vertices02, w150D6Packet0132_vertices03, w150D6Packet0132_vertices04, w150D6Packet0132_vertices05] <;> decide

theorem w150D6Packet0132_vertices_all_standard : sliceLedger w150D6Packet0132Packet.geometry.vertices (w150D6Packet0132Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0132_vertices_all

theorem w150D6Packet0132_planes01 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes02 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes03 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes04 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes05 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes06 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes07 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes08 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes09 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes10 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0132_planes11 : sliceAll w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0132_planes_all : sliceLedger w150D6Packet0132Packet.geometry.planes (fun G => G.check w150D6Packet0132Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_planes01, w150D6Packet0132_planes02, w150D6Packet0132_planes03, w150D6Packet0132_planes04, w150D6Packet0132_planes05, w150D6Packet0132_planes06, w150D6Packet0132_planes07, w150D6Packet0132_planes08, w150D6Packet0132_planes09, w150D6Packet0132_planes10, w150D6Packet0132_planes11] <;> decide

theorem w150D6Packet0132_pairs01 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs02 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs03 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs04 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs05 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs06 : sliceAll (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 20 2 = true := by
  decide +kernel

theorem w150D6Packet0132_pairs_all : sliceLedger (List.range w150D6Packet0132Packet.geometry.faces.length) w150D6Packet0132Packet.pairTests 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_pairs01, w150D6Packet0132_pairs02, w150D6Packet0132_pairs03, w150D6Packet0132_pairs04, w150D6Packet0132_pairs05, w150D6Packet0132_pairs06] <;> decide

theorem w150D6Packet0132_volumes01 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes02 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes03 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes04 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes05 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes06 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes07 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes08 : sliceAll (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 1 = true := by
  decide +kernel

theorem w150D6Packet0132_volumes_all : sliceLedger (List.finRange w150D6Packet0132Packet.masses.length) (w150D6Packet0132Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0132_volumes01, w150D6Packet0132_volumes02, w150D6Packet0132_volumes03, w150D6Packet0132_volumes04, w150D6Packet0132_volumes05, w150D6Packet0132_volumes06, w150D6Packet0132_volumes07, w150D6Packet0132_volumes08] <;> decide

def w150D6Packet0132 : List (ChamberPacket 5) := [w150D6Packet0132Packet]

theorem w150D6Packet0132_checked : w150D6Packet0132.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0132_misc w150D6Packet0132_vertices_all_standard w150D6Packet0132_planes_all w150D6Packet0132_pairs_all w150D6Packet0132_volumes_all, rfl⟩

theorem w150D6Packet0132_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0132) 32651735040000000000000 1401774838200 = true := by decide +kernel


end Goldbach.DS7.Finite
