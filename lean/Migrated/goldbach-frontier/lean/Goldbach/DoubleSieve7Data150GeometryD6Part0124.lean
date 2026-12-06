import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part028
import Goldbach.DoubleSieve7Data150MassD6Part029
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0124Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9856, 10899, 11163, 12821, 13115, 17746], 21⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 3, 6, 4, 5], ![0, 2, 3, 6, 7, 8], ![0, 2, 3, 6, 5, 8], ![0, 2, 3, 7, 9, 8], ![0, 2, 7, 10, 9, 8], ![0, 11, 7, 10, 9, 8], ![0, 11, 12, 10, 9, 8], ![0, 11, 12, 13, 9, 8], ![0, 11, 12, 13, 14, 8], ![0, 11, 12, 15, 13, 14], ![0, 11, 12, 15, 14, 16], ![0, 11, 17, 15, 13, 14], ![0, 11, 17, 15, 14, 16], ![0, 11, 17, 18, 15, 13], ![0, 19, 1, 2, 3, 5], ![0, 19, 12, 10, 9, 8], ![0, 19, 12, 13, 9, 8], ![0, 19, 12, 13, 14, 8], ![0, 19, 12, 15, 13, 14], ![0, 19, 12, 15, 14, 16], ![0, 19, 2, 10, 9, 8], ![0, 19, 2, 3, 5, 8], ![0, 19, 2, 3, 9, 8], ![0, 19, 13, 1, 3, 5], ![0, 19, 13, 3, 5, 8], ![0, 19, 13, 3, 9, 8], ![0, 19, 13, 1, 5, 8], ![0, 19, 13, 1, 14, 8]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨25758, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩], ⟨0, 24018⟩⟩, [0, 15], [6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 60180⟩⟩, [0], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 15, 24], [3, 21, 22, 23, 25, 26]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 64⟩, ⟨0, 64⟩], ⟨0, 137232⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 52⟩, ⟨0, 76⟩], ⟨0, 137232⟩⟩, [1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 29⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 52884⟩⟩, [1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10488, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 16⟩], ⟨0, 45084⟩⟩, [6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [6], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨32, 0⟩, ⟨0, 0⟩], ⟨37284, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨2, 0⟩], ⟨0, 24996⟩⟩, [7, 16], [8, 9, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 2⟩], ⟨0, 47580⟩⟩, [7, 16], [10, 11, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨0, 255⟩, ⟨0, 255⟩, ⟨0, 480⟩, ⟨0, 30⟩], ⟨0, 424932⟩⟩, [8, 17], [9, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 2⟩], ⟨0, 39516⟩⟩, [8, 9, 17, 18], [10, 11, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [10, 19], [11, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨0, 2232⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 43668⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨6, 0⟩], ⟨0, 17772⟩⟩, [15], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨39, 0⟩, ⟨3, 0⟩, ⟨40, 0⟩, ⟨2, 0⟩], ⟨47580, 0⟩⟩, [16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨32, 0⟩, ⟨2, 0⟩], ⟨39516, 0⟩⟩, [16, 17, 18, 19, 20], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨10488, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨0, 29⟩, ⟨0, 32⟩, ⟨6, 0⟩], ⟨0, 10476⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 10488⟩⟩, [22, 25], [23, 26]⟩,
      ⟨⟨![⟨425, 0⟩, ⟨0, 221⟩, ⟨0, 221⟩, ⟨0, 416⟩, ⟨0, 26⟩], ⟨0, 302124⟩⟩, [24], [27, 28]⟩,
      ⟨⟨![⟨697, 0⟩, ⟨51, 0⟩, ⟨0, 493⟩, ⟨0, 416⟩, ⟨0, 26⟩], ⟨0, 178092⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨9775, 0⟩, ⟨0, 2907⟩, ⟨0, 7259⟩, ⟨0, 9568⟩, ⟨0, 598⟩], ⟨0, 6948852⟩⟩, [27], [28]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 17, 17, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [17, 17, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [18, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [19, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [20, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [1, 1, 1, 1, 1, 4, 4, 4, 21, 21, 21, 21, 21], [13, 13, 14, 14, 22, 22, 22, 23, 23, 23, 23, 23], [16, 17, 17, 22, 22, 22, 23, 23, 23, 23, 23], [17, 17, 22, 22, 22, 23, 23, 23, 23, 23], [18, 22, 22, 22, 23, 23, 23, 23, 23], [22, 22, 22, 23, 23, 23, 23, 23], [24, 24, 25, 25, 25, 25, 25], [26, 25, 25, 25, 25, 25], [25, 25, 25, 25, 25], [4, 4, 27, 27], [26, 28, 28], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0168 w150MassD6Chunk0168_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0169 w150MassD6Chunk0169_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0170 w150MassD6Chunk0170_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0171 w150MassD6Chunk0171_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0172 w150MassD6Chunk0172_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240990199428119146269888142355496341890398003639237816090624⟩

theorem w150D6Packet0124_misc : w150D6Packet0124Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0124_vertices01 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0124_vertices02 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0124_vertices03 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0124_vertices04 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0124_vertices05 : sliceAll w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0124_vertices_all : sliceLedger w150D6Packet0124Packet.geometry.vertices (fastVertexTest w150D6Packet0124Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_vertices01, w150D6Packet0124_vertices02, w150D6Packet0124_vertices03, w150D6Packet0124_vertices04, w150D6Packet0124_vertices05] <;> decide

theorem w150D6Packet0124_vertices_all_standard : sliceLedger w150D6Packet0124Packet.geometry.vertices (w150D6Packet0124Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0124_vertices_all

theorem w150D6Packet0124_planes01 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes02 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes03 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes04 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes05 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes06 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes07 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes08 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes09 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes10 : sliceAll w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0124_planes_all : sliceLedger w150D6Packet0124Packet.geometry.planes (fun G => G.check w150D6Packet0124Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_planes01, w150D6Packet0124_planes02, w150D6Packet0124_planes03, w150D6Packet0124_planes04, w150D6Packet0124_planes05, w150D6Packet0124_planes06, w150D6Packet0124_planes07, w150D6Packet0124_planes08, w150D6Packet0124_planes09, w150D6Packet0124_planes10] <;> decide

theorem w150D6Packet0124_pairs01 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs02 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs03 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs04 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs05 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs06 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs07 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs08 : sliceAll (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 28 1 = true := by
  decide +kernel

theorem w150D6Packet0124_pairs_all : sliceLedger (List.range w150D6Packet0124Packet.geometry.faces.length) w150D6Packet0124Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_pairs01, w150D6Packet0124_pairs02, w150D6Packet0124_pairs03, w150D6Packet0124_pairs04, w150D6Packet0124_pairs05, w150D6Packet0124_pairs06, w150D6Packet0124_pairs07, w150D6Packet0124_pairs08] <;> decide

theorem w150D6Packet0124_volumes01 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes02 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes03 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes04 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes05 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes06 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes07 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes08 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes09 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes10 : sliceAll (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0124_volumes_all : sliceLedger (List.finRange w150D6Packet0124Packet.masses.length) (w150D6Packet0124Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0124_volumes01, w150D6Packet0124_volumes02, w150D6Packet0124_volumes03, w150D6Packet0124_volumes04, w150D6Packet0124_volumes05, w150D6Packet0124_volumes06, w150D6Packet0124_volumes07, w150D6Packet0124_volumes08, w150D6Packet0124_volumes09, w150D6Packet0124_volumes10] <;> decide

def w150D6Packet0124 : List (ChamberPacket 5) := [w150D6Packet0124Packet]

theorem w150D6Packet0124_checked : w150D6Packet0124.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0124_misc w150D6Packet0124_vertices_all_standard w150D6Packet0124_planes_all w150D6Packet0124_pairs_all w150D6Packet0124_volumes_all, rfl⟩

theorem w150D6Packet0124_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0124) 32651735040000000000000 3593639252700 = true := by decide +kernel


end Goldbach.DS7.Finite
