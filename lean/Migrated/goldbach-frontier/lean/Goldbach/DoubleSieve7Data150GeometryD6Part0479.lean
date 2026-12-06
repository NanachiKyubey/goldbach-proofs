import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part135
import Goldbach.DoubleSieve7Data150MassD6Part136
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0479Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8670, 9039, 9777, 11952, 12024, 13338], 18⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 1, 3, 11, 9, 8], ![0, 1, 3, 11, 10, 8], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 6, 5, 8], ![0, 1, 12, 6, 10, 8], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 4, 5, 8], ![0, 13, 1, 4, 9, 8], ![0, 13, 1, 12, 7, 5], ![0, 13, 1, 12, 5, 8], ![0, 13, 14, 4, 5, 8], ![0, 13, 14, 4, 9, 8], ![0, 13, 14, 15, 5, 8], ![0, 13, 16, 12, 7, 5], ![0, 13, 16, 12, 5, 8], ![0, 13, 16, 15, 5, 8], ![0, 17, 12, 7, 6, 5], ![0, 17, 12, 6, 5, 8], ![0, 17, 12, 6, 10, 8], ![0, 17, 16, 12, 7, 5], ![0, 17, 16, 12, 5, 8], ![0, 17, 16, 15, 5, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨5628, 0⟩⟩, [0, 3, 4, 7, 12, 14, 15, 18, 19, 20], [1, 5, 6, 8, 13, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨77, 0⟩, ⟨26, 0⟩], ⟨89892, 0⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨9, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨5616, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 311⟩, ⟨0, 56⟩], ⟨0, 325884⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 15⟩], ⟨0, 16848⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 28⟩], ⟨0, 11220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨8, 0⟩, ⟨0, 44⟩, ⟨0, 231⟩, ⟨0, 78⟩], ⟨0, 269676⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 64⟩, ⟨0, 13⟩], ⟨0, 61776⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 22⟩, ⟨0, 55⟩], ⟨0, 61776⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5628, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5628, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 221⟩, ⟨169, 0⟩], ⟨0, 73164⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [16, 21, 27], [17, 22, 28]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 39396⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨78792, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11220⟩⟩, [25], [26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 7, 7, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 7, 7, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 0, 0, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [0, 0, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [18, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [19, 20, 0, 0, 0, 16, 16, 16, 16, 16, 16], [20, 0, 0, 0, 16, 16, 16, 16, 16, 16], [0, 0, 0, 16, 16, 16, 16, 16, 16], [18, 21, 16, 16, 16, 16, 16, 16], [21, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [22, 22, 23, 23, 23], [24, 23, 23, 23], [23, 23, 23], [18, 21], [21], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨7, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448237713234997274140409635907974031744624547069952⟩

theorem w150D6Packet0479_misc : w150D6Packet0479Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0479_vertices01 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0479_vertices02 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0479_vertices03 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0479_vertices04 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0479_vertices05 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0479_vertices_all : sliceLedger w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_vertices01, w150D6Packet0479_vertices02, w150D6Packet0479_vertices03, w150D6Packet0479_vertices04, w150D6Packet0479_vertices05] <;> decide

theorem w150D6Packet0479_vertices_all_standard : sliceLedger w150D6Packet0479Packet.geometry.vertices (w150D6Packet0479Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0479_vertices_all

theorem w150D6Packet0479_planes01 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes02 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes03 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes04 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes05 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes06 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes07 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes08 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0479_planes09 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0479_planes_all : sliceLedger w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_planes01, w150D6Packet0479_planes02, w150D6Packet0479_planes03, w150D6Packet0479_planes04, w150D6Packet0479_planes05, w150D6Packet0479_planes06, w150D6Packet0479_planes07, w150D6Packet0479_planes08, w150D6Packet0479_planes09] <;> decide

theorem w150D6Packet0479_pairs01 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs02 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs03 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs04 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs05 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs06 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs07 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs08 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0479_pairs_all : sliceLedger (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_pairs01, w150D6Packet0479_pairs02, w150D6Packet0479_pairs03, w150D6Packet0479_pairs04, w150D6Packet0479_pairs05, w150D6Packet0479_pairs06, w150D6Packet0479_pairs07, w150D6Packet0479_pairs08] <;> decide

theorem w150D6Packet0479_volumes01 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes02 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes03 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes04 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes05 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes06 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes07 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes08 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes09 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes10 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0479_volumes_all : sliceLedger (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_volumes01, w150D6Packet0479_volumes02, w150D6Packet0479_volumes03, w150D6Packet0479_volumes04, w150D6Packet0479_volumes05, w150D6Packet0479_volumes06, w150D6Packet0479_volumes07, w150D6Packet0479_volumes08, w150D6Packet0479_volumes09, w150D6Packet0479_volumes10] <;> decide

def w150D6Packet0479 : List (ChamberPacket 5) := [w150D6Packet0479Packet]

theorem w150D6Packet0479_checked : w150D6Packet0479.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0479_misc w150D6Packet0479_vertices_all_standard w150D6Packet0479_planes_all w150D6Packet0479_pairs_all w150D6Packet0479_volumes_all, rfl⟩

theorem w150D6Packet0479_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0479) 32651735040000000000000 470175840000 = true := by decide +kernel


end Goldbach.DS7.Finite
