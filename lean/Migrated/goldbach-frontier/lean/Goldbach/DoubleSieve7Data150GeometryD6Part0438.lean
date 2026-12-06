import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part127
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0438Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10229, 10646, 11046, 11846, 15954, 19479], 22⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 5], ![0, 2, 9, 3, 4, 5], ![0, 2, 9, 10, 4, 5], ![0, 2, 9, 10, 11, 5], ![0, 12, 2, 9, 10, 11], ![0, 12, 13, 2, 10, 11], ![0, 12, 13, 14, 2, 11], ![0, 12, 13, 14, 15, 11], ![0, 16, 6, 2, 4, 5], ![0, 16, 6, 7, 2, 5], ![0, 16, 6, 7, 8, 5], ![0, 16, 2, 10, 4, 5], ![0, 16, 2, 10, 11, 5], ![0, 16, 17, 6, 4, 5], ![0, 16, 17, 6, 8, 5], ![0, 16, 17, 10, 4, 5], ![0, 16, 17, 10, 11, 5], ![0, 16, 17, 18, 6, 4], ![0, 16, 17, 18, 10, 4], ![0, 16, 17, 18, 13, 10], ![0, 16, 17, 13, 10, 11], ![0, 16, 17, 13, 15, 11], ![0, 16, 13, 2, 10, 11], ![0, 16, 13, 14, 2, 11], ![0, 16, 13, 14, 15, 11]], [
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15684, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 4284⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [0, 1, 2, 3, 11, 12, 13, 16, 17, 20], [7, 8, 9, 10, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [0, 1, 2, 3], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15684, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11492⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 90000⟩⟩, [4, 5, 6], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 15720⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [9, 26], [10, 27]⟩,
      ⟨⟨![⟨2856, 0⟩, ⟨2864, 0⟩, ⟨2695, 0⟩, ⟨2805, 0⟩, ⟨0, 102⟩], ⟨5608368, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 56⟩, ⟨0, 53⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [11, 12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103224⟩⟩, [11, 12, 13], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨56, 0⟩, ⟨0, 165⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 112⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 141072⟩⟩, [14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 165⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [14, 15], [25, 26, 27]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨1007, 0⟩, ⟨931, 0⟩, ⟨969, 0⟩, ⟨0, 51⟩], ⟨1926780, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 59⟩, ⟨0, 55⟩, ⟨0, 57⟩, ⟨3, 0⟩], ⟨0, 113340⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103224⟩⟩, [16, 17], [20, 21, 22]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨59, 0⟩, ⟨0, 173⟩, ⟨0, 57⟩, ⟨3, 0⟩], ⟨0, 113340⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 59⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 141072⟩⟩, [18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 220⟩, ⟨0, 110⟩, ⟨0, 47⟩], ⟨0, 254412⟩⟩, [18, 19], [23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 3372⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨33, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 144444⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨44, 0⟩, ⟨0, 264⟩, ⟨0, 110⟩, ⟨0, 47⟩], ⟨0, 254412⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨88, 0⟩, ⟨0, 583⟩, ⟨0, 165⟩, ⟨6, 0⟩], ⟨0, 329904⟩⟩, [25], [26, 27]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [5, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19], [18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19], [20, 21, 21, 22, 22, 22, 2, 2, 23, 23, 23], [21, 21, 22, 22, 22, 2, 2, 23, 23, 23], [24, 25, 25, 25, 26, 26, 23, 23, 23], [25, 25, 25, 26, 26, 23, 23, 23], [27, 2, 28, 28, 23, 23, 23], [29, 28, 28, 23, 23, 23], [28, 28, 23, 23, 23], [30, 23, 23, 23], [23, 23, 23], [31, 31], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754549001341749797137457865514816861878148399104⟩

theorem w150D6Packet0438_misc : w150D6Packet0438Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0438_vertices01 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0438_vertices02 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0438_vertices03 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0438_vertices04 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0438_vertices05 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0438_vertices_all : sliceLedger w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_vertices01, w150D6Packet0438_vertices02, w150D6Packet0438_vertices03, w150D6Packet0438_vertices04, w150D6Packet0438_vertices05] <;> decide

theorem w150D6Packet0438_vertices_all_standard : sliceLedger w150D6Packet0438Packet.geometry.vertices (w150D6Packet0438Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0438_vertices_all

theorem w150D6Packet0438_planes01 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes02 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes03 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes04 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes05 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes06 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes07 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes08 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes09 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes10 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0438_planes11 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 30 2 = true := by
  decide +kernel

theorem w150D6Packet0438_planes_all : sliceLedger w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_planes01, w150D6Packet0438_planes02, w150D6Packet0438_planes03, w150D6Packet0438_planes04, w150D6Packet0438_planes05, w150D6Packet0438_planes06, w150D6Packet0438_planes07, w150D6Packet0438_planes08, w150D6Packet0438_planes09, w150D6Packet0438_planes10, w150D6Packet0438_planes11] <;> decide

theorem w150D6Packet0438_pairs01 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs02 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs03 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs04 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs05 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs06 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs07 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0438_pairs_all : sliceLedger (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_pairs01, w150D6Packet0438_pairs02, w150D6Packet0438_pairs03, w150D6Packet0438_pairs04, w150D6Packet0438_pairs05, w150D6Packet0438_pairs06, w150D6Packet0438_pairs07] <;> decide

theorem w150D6Packet0438_volumes01 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes02 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes03 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes04 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes05 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes06 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes07 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes08 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes09 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes10 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0438_volumes_all : sliceLedger (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_volumes01, w150D6Packet0438_volumes02, w150D6Packet0438_volumes03, w150D6Packet0438_volumes04, w150D6Packet0438_volumes05, w150D6Packet0438_volumes06, w150D6Packet0438_volumes07, w150D6Packet0438_volumes08, w150D6Packet0438_volumes09, w150D6Packet0438_volumes10] <;> decide

def w150D6Packet0438 : List (ChamberPacket 5) := [w150D6Packet0438Packet]

theorem w150D6Packet0438_checked : w150D6Packet0438.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0438_misc w150D6Packet0438_vertices_all_standard w150D6Packet0438_planes_all w150D6Packet0438_pairs_all w150D6Packet0438_volumes_all, rfl⟩

theorem w150D6Packet0438_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0438) 32651735040000000000000 6933478850400 = true := by decide +kernel


end Goldbach.DS7.Finite
