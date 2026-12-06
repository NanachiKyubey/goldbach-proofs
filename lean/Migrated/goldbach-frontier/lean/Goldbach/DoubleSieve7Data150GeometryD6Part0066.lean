import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part014
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0066Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10768, 11062, 11809, 12227, 13430, 16304], 21⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 13, 3, 4, 5], ![0, 9, 13, 14, 3, 5], ![0, 9, 13, 14, 15, 3], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 7, 4, 5], ![0, 16, 1, 7, 8, 5], ![0, 16, 10, 2, 4, 5], ![0, 16, 10, 11, 4, 5], ![0, 16, 10, 11, 12, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 11, 4, 5], ![0, 16, 17, 11, 12, 5], ![0, 16, 17, 18, 8, 5], ![0, 16, 17, 18, 12, 5], ![0, 16, 1, 6, 7, 8], ![0, 16, 19, 6, 7, 8], ![0, 16, 19, 17, 7, 8], ![0, 16, 19, 17, 18, 8]], [
      ⟨⟨![⟨0, 201⟩, ⟨0, 201⟩, ⟨0, 266⟩, ⟨0, 221⟩, ⟨0, 221⟩], ⟨0, 626724⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 8], [5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 1932⟩⟩, [0, 1, 2, 3], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨20, 0⟩, ⟨0, 45⟩, ⟨0, 221⟩, ⟨0, 0⟩], ⟨0, 133452⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨0, 32⟩, ⟨0, 45⟩, ⟨0, 221⟩, ⟨0, 0⟩], ⟨0, 133452⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17460⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [6, 12, 18, 22], [7, 13, 19, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨8, 0⟩], ⟨8928, 0⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩], ⟨66960, 0⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨26, 0⟩], ⟨29016, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 117⟩, ⟨0, 221⟩, ⟨0, 72⟩], ⟨0, 294156⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨52, 0⟩, ⟨273, 0⟩, ⟨221, 0⟩, ⟨120, 0⟩], ⟨412884, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [14, 15, 16], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 104⟩, ⟨0, 117⟩, ⟨0, 221⟩, ⟨0, 72⟩], ⟨0, 294156⟩⟩, [15, 20], [16, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 28716⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨9894, 0⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 28716⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 201⟩, ⟨0, 305⟩, ⟨0, 136⟩], ⟨0, 407820⟩⟩, [26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [28], [29]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [12, 12, 12, 2, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [13, 14, 15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [16, 15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [15, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20], [9, 9, 22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [11, 22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [22, 22, 22, 22, 22, 22, 20, 20, 20, 20], [21, 23, 23, 24, 24, 20, 20, 20, 20], [23, 23, 24, 24, 20, 20, 20, 20], [11, 25, 25, 20, 20, 20, 20], [25, 25, 20, 20, 20, 20], [23, 20, 20, 20, 20], [20, 20, 20, 20], [26, 26, 26], [27, 27], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0081 w150MassD6Chunk0081_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056682219720045058822560077843754971592157225971800661295104⟩

theorem w150D6Packet0066_misc : w150D6Packet0066Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0066_vertices01 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0066_vertices02 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0066_vertices03 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0066_vertices04 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0066_vertices05 : sliceAll w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0066_vertices_all : sliceLedger w150D6Packet0066Packet.geometry.vertices (fastVertexTest w150D6Packet0066Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_vertices01, w150D6Packet0066_vertices02, w150D6Packet0066_vertices03, w150D6Packet0066_vertices04, w150D6Packet0066_vertices05] <;> decide

theorem w150D6Packet0066_vertices_all_standard : sliceLedger w150D6Packet0066Packet.geometry.vertices (w150D6Packet0066Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0066_vertices_all

theorem w150D6Packet0066_planes01 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes02 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes03 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes04 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes05 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes06 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes07 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes08 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes09 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0066_planes10 : sliceAll w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0066_planes_all : sliceLedger w150D6Packet0066Packet.geometry.planes (fun G => G.check w150D6Packet0066Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_planes01, w150D6Packet0066_planes02, w150D6Packet0066_planes03, w150D6Packet0066_planes04, w150D6Packet0066_planes05, w150D6Packet0066_planes06, w150D6Packet0066_planes07, w150D6Packet0066_planes08, w150D6Packet0066_planes09, w150D6Packet0066_planes10] <;> decide

theorem w150D6Packet0066_pairs01 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs02 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs03 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs04 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs05 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs06 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs07 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs08 : sliceAll (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0066_pairs_all : sliceLedger (List.range w150D6Packet0066Packet.geometry.faces.length) w150D6Packet0066Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_pairs01, w150D6Packet0066_pairs02, w150D6Packet0066_pairs03, w150D6Packet0066_pairs04, w150D6Packet0066_pairs05, w150D6Packet0066_pairs06, w150D6Packet0066_pairs07, w150D6Packet0066_pairs08] <;> decide

theorem w150D6Packet0066_volumes01 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes02 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes03 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes04 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes05 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes06 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes07 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes08 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes09 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes10 : sliceAll (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0066_volumes_all : sliceLedger (List.finRange w150D6Packet0066Packet.masses.length) (w150D6Packet0066Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0066_volumes01, w150D6Packet0066_volumes02, w150D6Packet0066_volumes03, w150D6Packet0066_volumes04, w150D6Packet0066_volumes05, w150D6Packet0066_volumes06, w150D6Packet0066_volumes07, w150D6Packet0066_volumes08, w150D6Packet0066_volumes09, w150D6Packet0066_volumes10] <;> decide

def w150D6Packet0066 : List (ChamberPacket 5) := [w150D6Packet0066Packet]

theorem w150D6Packet0066_checked : w150D6Packet0066.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0066_misc w150D6Packet0066_vertices_all_standard w150D6Packet0066_planes_all w150D6Packet0066_pairs_all w150D6Packet0066_volumes_all, rfl⟩

theorem w150D6Packet0066_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0066) 32651735040000000000000 811900106100 = true := by decide +kernel


end Goldbach.DS7.Finite
