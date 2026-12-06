import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part116
import Goldbach.DoubleSieve7Data150MassD6Part117
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0400Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11046, 11931, 12519, 14103, 15983, 17218], 23⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 4], ![0, 1, 8, 2, 3, 5], ![0, 2, 9, 3, 4, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 6, 9, 3, 4], ![0, 1, 6, 10, 7, 4], ![0, 1, 6, 10, 9, 4], ![0, 11, 8, 2, 3, 5], ![0, 11, 8, 9, 3, 5], ![0, 11, 2, 9, 3, 5], ![0, 11, 12, 8, 2, 3], ![0, 11, 12, 13, 8, 3], ![0, 11, 12, 13, 14, 3], ![0, 12, 15, 1, 6, 3], ![0, 12, 15, 1, 8, 3], ![0, 12, 15, 13, 8, 3], ![0, 12, 15, 13, 14, 3], ![0, 12, 15, 16, 6, 3], ![0, 12, 15, 16, 14, 3], ![0, 12, 1, 6, 2, 3], ![0, 12, 1, 8, 2, 3]], [
      ⟨⟨![⟨0, 110⟩, ⟨0, 157⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 55⟩], ⟨0, 262992⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨141, 0⟩, ⟨55, 0⟩, ⟨86, 0⟩, ⟨0, 55⟩], ⟨169896, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨157, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨55, 0⟩], ⟨212832, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨107928, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨149, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨191364, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩], ⟨0, 46548⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 102⟩, ⟨0, 110⟩, ⟨0, 102⟩, ⟨0, 55⟩], ⟨0, 262992⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨149, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨216444, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨84600, 0⟩⟩, [4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 4428⟩⟩, [4], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 149⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 149⟩], ⟨0, 268200⟩⟩, [4], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 72024⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨80952, 0⟩⟩, [5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨80952, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩, ⟨51, 0⟩], ⟨93120, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨12948, 0⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 36204⟩⟩, [10], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [11], [13, 14, 15]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 14772⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 31740⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [14, 18], [15, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 45732⟩⟩, [16, 17], [20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨42084, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [20], [21]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 15, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [17, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [18, 19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21], [24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 21, 21, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21], [27, 28, 28, 29, 29, 30, 30], [28, 28, 29, 29, 30, 30], [26, 31, 31, 30, 30], [31, 31, 30, 30], [32, 30, 30], [30, 30], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0695 w150MassD6Chunk0695_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0695 w150MassD6Chunk0695_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0695 w150MassD6Chunk0695_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0695 w150MassD6Chunk0695_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0695 w150MassD6Chunk0695_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0696 w150MassD6Chunk0696_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0697 w150MassD6Chunk0697_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0697 w150MassD6Chunk0697_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0697 w150MassD6Chunk0697_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0697 w150MassD6Chunk0697_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0697 w150MassD6Chunk0697_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0698 w150MassD6Chunk0698_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0698 w150MassD6Chunk0698_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0698 w150MassD6Chunk0698_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0698 w150MassD6Chunk0698_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0698 w150MassD6Chunk0698_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0699 w150MassD6Chunk0699_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0699 w150MassD6Chunk0699_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858486723826487054754449679274346195874029100310959339192390841794560⟩

theorem w150D6Packet0400_misc : w150D6Packet0400Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0400_vertices01 : sliceAll w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0400_vertices02 : sliceAll w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0400_vertices03 : sliceAll w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0400_vertices04 : sliceAll w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0400_vertices05 : sliceAll w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 16 1 = true := by
  decide +kernel

theorem w150D6Packet0400_vertices_all : sliceLedger w150D6Packet0400Packet.geometry.vertices (fastVertexTest w150D6Packet0400Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0400_vertices01, w150D6Packet0400_vertices02, w150D6Packet0400_vertices03, w150D6Packet0400_vertices04, w150D6Packet0400_vertices05] <;> decide

theorem w150D6Packet0400_vertices_all_standard : sliceLedger w150D6Packet0400Packet.geometry.vertices (w150D6Packet0400Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0400_vertices_all

theorem w150D6Packet0400_planes01 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes02 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes03 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes04 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes05 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes06 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes07 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes08 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes09 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes10 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes11 : sliceAll w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0400_planes_all : sliceLedger w150D6Packet0400Packet.geometry.planes (fun G => G.check w150D6Packet0400Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0400_planes01, w150D6Packet0400_planes02, w150D6Packet0400_planes03, w150D6Packet0400_planes04, w150D6Packet0400_planes05, w150D6Packet0400_planes06, w150D6Packet0400_planes07, w150D6Packet0400_planes08, w150D6Packet0400_planes09, w150D6Packet0400_planes10, w150D6Packet0400_planes11] <;> decide

theorem w150D6Packet0400_pairs01 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs02 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs03 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs04 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs05 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs06 : sliceAll (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0400_pairs_all : sliceLedger (List.range w150D6Packet0400Packet.geometry.faces.length) w150D6Packet0400Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0400_pairs01, w150D6Packet0400_pairs02, w150D6Packet0400_pairs03, w150D6Packet0400_pairs04, w150D6Packet0400_pairs05, w150D6Packet0400_pairs06] <;> decide

theorem w150D6Packet0400_volumes01 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes02 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes03 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes04 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes05 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes06 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes07 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes08 : sliceAll (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0400_volumes_all : sliceLedger (List.finRange w150D6Packet0400Packet.masses.length) (w150D6Packet0400Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0400_volumes01, w150D6Packet0400_volumes02, w150D6Packet0400_volumes03, w150D6Packet0400_volumes04, w150D6Packet0400_volumes05, w150D6Packet0400_volumes06, w150D6Packet0400_volumes07, w150D6Packet0400_volumes08] <;> decide

def w150D6Packet0400 : List (ChamberPacket 5) := [w150D6Packet0400Packet]

theorem w150D6Packet0400_checked : w150D6Packet0400.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0400_misc w150D6Packet0400_vertices_all_standard w150D6Packet0400_planes_all w150D6Packet0400_pairs_all w150D6Packet0400_volumes_all, rfl⟩

theorem w150D6Packet0400_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0400) 32651735040000000000000 6483154209960 = true := by decide +kernel


end Goldbach.DS7.Finite
