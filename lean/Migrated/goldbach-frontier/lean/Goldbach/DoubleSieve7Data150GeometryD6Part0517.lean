import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0517Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8268, 8604, 9156, 11940, 12132, 14700], 18⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 8, 6, 4], ![0, 1, 2, 8, 9, 4], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 11, 10], ![0, 1, 3, 6, 4, 11], ![0, 1, 8, 6, 4, 11], ![0, 1, 8, 9, 4, 11], ![0, 1, 8, 9, 12, 11], ![0, 13, 3, 4, 5, 10], ![0, 13, 3, 4, 11, 10], ![0, 13, 3, 6, 4, 11], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 4], ![0, 16, 2, 7, 3, 6], ![0, 16, 2, 7, 8, 6], ![0, 16, 2, 8, 6, 4], ![0, 16, 2, 8, 9, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 2, 9, 4], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 106⟩], ⟨0, 56544⟩⟩, [0, 6, 7], [1, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 6, 7, 8, 18, 19, 20, 27], [3, 4, 5, 9, 10, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22980, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨19608, 0⟩⟩, [6, 12, 15, 24], [7, 13, 16, 25]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 24⟩], ⟨0, 5916⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44916⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨77, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨34, 0⟩, ⟨0, 68⟩], ⟨11856, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 3876⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 43⟩], ⟨0, 40116⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 31992⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 0, 2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 2, 2, 5, 5, 5, 17, 17, 17], [16, 16, 2, 2, 5, 5, 5, 17, 17, 17], [2, 18, 18, 5, 5, 5, 17, 17, 17], [18, 18, 5, 5, 5, 17, 17, 17], [19, 5, 5, 5, 17, 17, 17], [5, 5, 5, 17, 17, 17], [9, 14, 20, 20, 20], [14, 20, 20, 20], [20, 20, 20], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0892 w150MassD6Chunk0892_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0893 w150MassD6Chunk0893_checked ⟨13, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209492331661115698622034754590370808780113838080⟩

theorem w150D6Packet0517_misc : w150D6Packet0517Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0517_vertices01 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0517_vertices02 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0517_vertices03 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0517_vertices04 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0517_vertices05 : sliceAll w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0517_vertices_all : sliceLedger w150D6Packet0517Packet.geometry.vertices (fastVertexTest w150D6Packet0517Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_vertices01, w150D6Packet0517_vertices02, w150D6Packet0517_vertices03, w150D6Packet0517_vertices04, w150D6Packet0517_vertices05] <;> decide

theorem w150D6Packet0517_vertices_all_standard : sliceLedger w150D6Packet0517Packet.geometry.vertices (w150D6Packet0517Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0517_vertices_all

theorem w150D6Packet0517_planes01 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes02 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes03 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes04 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes05 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes06 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes07 : sliceAll w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0517_planes_all : sliceLedger w150D6Packet0517Packet.geometry.planes (fun G => G.check w150D6Packet0517Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_planes01, w150D6Packet0517_planes02, w150D6Packet0517_planes03, w150D6Packet0517_planes04, w150D6Packet0517_planes05, w150D6Packet0517_planes06, w150D6Packet0517_planes07] <;> decide

theorem w150D6Packet0517_pairs01 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs02 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs03 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs04 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs05 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs06 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs07 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs08 : sliceAll (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0517_pairs_all : sliceLedger (List.range w150D6Packet0517Packet.geometry.faces.length) w150D6Packet0517Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_pairs01, w150D6Packet0517_pairs02, w150D6Packet0517_pairs03, w150D6Packet0517_pairs04, w150D6Packet0517_pairs05, w150D6Packet0517_pairs06, w150D6Packet0517_pairs07, w150D6Packet0517_pairs08] <;> decide

theorem w150D6Packet0517_volumes01 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes02 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes03 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes04 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes05 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes06 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes07 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes08 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes09 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes10 : sliceAll (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0517_volumes_all : sliceLedger (List.finRange w150D6Packet0517Packet.masses.length) (w150D6Packet0517Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0517_volumes01, w150D6Packet0517_volumes02, w150D6Packet0517_volumes03, w150D6Packet0517_volumes04, w150D6Packet0517_volumes05, w150D6Packet0517_volumes06, w150D6Packet0517_volumes07, w150D6Packet0517_volumes08, w150D6Packet0517_volumes09, w150D6Packet0517_volumes10] <;> decide

def w150D6Packet0517 : List (ChamberPacket 5) := [w150D6Packet0517Packet]

theorem w150D6Packet0517_checked : w150D6Packet0517.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0517_misc w150D6Packet0517_vertices_all_standard w150D6Packet0517_planes_all w150D6Packet0517_pairs_all w150D6Packet0517_volumes_all, rfl⟩

theorem w150D6Packet0517_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0517) 32651735040000000000000 23077324800 = true := by decide +kernel


end Goldbach.DS7.Finite
