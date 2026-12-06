import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part087
import Goldbach.DoubleSieve7Data150MassD6Part088
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0321Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9900, 10432, 11322, 11622, 13484, 15240], 20⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 8, 11, 10], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 6, 11, 10], ![0, 1, 3, 6, 5, 10], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 6, 11, 10], ![0, 1, 12, 6, 5, 10], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 8, 11, 10], ![0, 13, 1, 12, 11, 10], ![0, 13, 14, 8, 9, 10], ![0, 13, 14, 8, 11, 10], ![0, 13, 14, 15, 9, 10], ![0, 16, 3, 8, 9, 10], ![0, 16, 3, 8, 11, 10], ![0, 16, 3, 4, 9, 10], ![0, 16, 3, 4, 5, 10], ![0, 16, 3, 6, 11, 10], ![0, 16, 3, 6, 5, 10], ![0, 16, 14, 8, 9, 10], ![0, 16, 14, 8, 11, 10], ![0, 16, 14, 15, 9, 10], ![0, 16, 17, 4, 9, 10], ![0, 16, 17, 4, 5, 10], ![0, 16, 17, 15, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨29784, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [3, 12, 15, 18, 24], [4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 735⟩], ⟨0, 513720⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨0, 359⟩, ⟨393, 0⟩, ⟨0, 735⟩], ⟨0, 442296⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨64, 0⟩, ⟨0, 671⟩, ⟨833, 0⟩, ⟨833, 0⟩], ⟨725064, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 544⟩, ⟨2464, 0⟩, ⟨0, 10065⟩, ⟨12495, 0⟩, ⟨12495, 0⟩], ⟨10875960, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1376, 0⟩, ⟨0, 1632⟩, ⟨731, 0⟩, ⟨0, 2277⟩, ⟨0, 31605⟩], ⟨0, 22375656⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨13, 0⟩, ⟨0, 51⟩, ⟨637, 0⟩], ⟨373800, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 32⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 637⟩], ⟨0, 445224⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [18, 19, 24, 25, 26], [20, 21, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [18, 19, 20, 27], [21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 1800⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨15888, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [6, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [6, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21], [18, 18, 19, 19, 20, 20, 20, 21, 21, 21], [19, 22, 22, 20, 20, 20, 21, 21, 21], [22, 22, 20, 20, 20, 21, 21, 21], [23, 20, 20, 20, 21, 21, 21], [20, 20, 20, 21, 21, 21], [6, 17, 18, 18, 18], [17, 18, 18, 18], [18, 18, 18], [19, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0520 w150MassD6Chunk0520_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0521 w150MassD6Chunk0521_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0522 w150MassD6Chunk0522_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0523 w150MassD6Chunk0523_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0524 w150MassD6Chunk0524_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072660851465084627823981968867080920432464105557573758060188022129139454126639275835392⟩

theorem w150D6Packet0321_misc : w150D6Packet0321Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0321_vertices01 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0321_vertices02 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0321_vertices03 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0321_vertices04 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0321_vertices05 : sliceAll w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0321_vertices_all : sliceLedger w150D6Packet0321Packet.geometry.vertices (fastVertexTest w150D6Packet0321Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_vertices01, w150D6Packet0321_vertices02, w150D6Packet0321_vertices03, w150D6Packet0321_vertices04, w150D6Packet0321_vertices05] <;> decide

theorem w150D6Packet0321_vertices_all_standard : sliceLedger w150D6Packet0321Packet.geometry.vertices (w150D6Packet0321Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0321_vertices_all

theorem w150D6Packet0321_planes01 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes02 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes03 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes04 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes05 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes06 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes07 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes08 : sliceAll w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0321_planes_all : sliceLedger w150D6Packet0321Packet.geometry.planes (fun G => G.check w150D6Packet0321Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_planes01, w150D6Packet0321_planes02, w150D6Packet0321_planes03, w150D6Packet0321_planes04, w150D6Packet0321_planes05, w150D6Packet0321_planes06, w150D6Packet0321_planes07, w150D6Packet0321_planes08] <;> decide

theorem w150D6Packet0321_pairs01 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs02 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs03 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs04 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs05 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs06 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs07 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs08 : sliceAll (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0321_pairs_all : sliceLedger (List.range w150D6Packet0321Packet.geometry.faces.length) w150D6Packet0321Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_pairs01, w150D6Packet0321_pairs02, w150D6Packet0321_pairs03, w150D6Packet0321_pairs04, w150D6Packet0321_pairs05, w150D6Packet0321_pairs06, w150D6Packet0321_pairs07, w150D6Packet0321_pairs08] <;> decide

theorem w150D6Packet0321_volumes01 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes02 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes03 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes04 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes05 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes06 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes07 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes08 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes09 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes10 : sliceAll (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0321_volumes_all : sliceLedger (List.finRange w150D6Packet0321Packet.masses.length) (w150D6Packet0321Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0321_volumes01, w150D6Packet0321_volumes02, w150D6Packet0321_volumes03, w150D6Packet0321_volumes04, w150D6Packet0321_volumes05, w150D6Packet0321_volumes06, w150D6Packet0321_volumes07, w150D6Packet0321_volumes08, w150D6Packet0321_volumes09, w150D6Packet0321_volumes10] <;> decide

def w150D6Packet0321 : List (ChamberPacket 5) := [w150D6Packet0321Packet]

theorem w150D6Packet0321_checked : w150D6Packet0321.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0321_misc w150D6Packet0321_vertices_all_standard w150D6Packet0321_planes_all w150D6Packet0321_pairs_all w150D6Packet0321_volumes_all, rfl⟩

theorem w150D6Packet0321_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0321) 32651735040000000000000 265221628800 = true := by decide +kernel


end Goldbach.DS7.Finite
