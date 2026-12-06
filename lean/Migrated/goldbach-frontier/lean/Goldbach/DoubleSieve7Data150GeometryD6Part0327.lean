import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part090
import Goldbach.DoubleSieve7Data150MassD6Part091
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0327Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11860, 12672, 13584, 14208, 16184, 17892], 24⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 11, 1, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 13, 12, 8], ![0, 9, 14, 13, 12, 8], ![0, 15, 1, 2, 3, 4], ![0, 15, 1, 2, 6, 4], ![0, 15, 1, 8, 2, 6], ![0, 15, 16, 1, 6, 4], ![0, 15, 16, 1, 8, 6], ![0, 15, 16, 17, 1, 4], ![0, 15, 16, 17, 11, 1], ![0, 15, 16, 11, 1, 8], ![0, 15, 16, 11, 12, 8], ![0, 15, 18, 1, 3, 4], ![0, 15, 18, 17, 1, 4], ![0, 15, 18, 17, 11, 1], ![0, 15, 18, 10, 11, 1], ![0, 15, 10, 11, 1, 8], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 13, 12, 8], ![0, 19, 8, 2, 6, 7], ![0, 19, 15, 8, 2, 6], ![0, 19, 15, 16, 8, 6], ![0, 19, 15, 16, 12, 8], ![0, 19, 15, 13, 12, 8], ![0, 19, 14, 13, 12, 8]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨28440, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨30, 0⟩], ⟨1188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4], [5, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31788⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 1800⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨63048, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨36048, 0⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 48⟩, ⟨0, 33⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨424440, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨478008, 0⟩⟩, [8, 9, 11], [10, 12]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 848⟩, ⟨0, 113⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1600008⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 52104⟩⟩, [8, 9, 10, 11, 12], [13, 14, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 816⟩, ⟨0, 81⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1564296⟩⟩, [8, 9, 10], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 752⟩, ⟨0, 17⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1492872⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 29784⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 64⟩, ⟨671, 0⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 725064⟩⟩, [11, 12, 13, 14, 15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [13, 18], [14, 19]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨13, 0⟩, ⟨0, 51⟩, ⟨637, 0⟩], ⟨373800, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 376⟩, ⟨13, 0⟩, ⟨0, 395⟩, ⟨637, 0⟩], ⟨0, 10104⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [17], [20]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 408⟩, ⟨0, 17⟩, ⟨0, 393⟩, ⟨735, 0⟩], ⟨22680, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨359, 0⟩, ⟨0, 393⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [24], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [25, 26, 27, 28], [29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [26, 27], [28]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [4, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 13, 13, 16, 16, 17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [13, 13, 16, 16, 17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [19, 20, 20, 17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [20, 20, 17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [21, 17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [17, 17, 17, 17, 18, 18, 18, 15, 15, 15, 15, 15, 15], [22, 22, 23, 24, 24, 24, 15, 15, 15, 15, 15, 15], [19, 25, 24, 24, 24, 15, 15, 15, 15, 15, 15], [25, 24, 24, 24, 15, 15, 15, 15, 15, 15], [24, 24, 24, 15, 15, 15, 15, 15, 15], [26, 27, 15, 15, 15, 15, 15, 15], [27, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [28, 28, 28, 28, 29], [30, 30, 29, 31], [32, 33, 31], [33, 31], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0540 w150MassD6Chunk0540_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0540 w150MassD6Chunk0540_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0540 w150MassD6Chunk0540_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0541 w150MassD6Chunk0541_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0542 w150MassD6Chunk0542_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0542 w150MassD6Chunk0542_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0542 w150MassD6Chunk0542_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0542 w150MassD6Chunk0542_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0542 w150MassD6Chunk0542_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0543 w150MassD6Chunk0543_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0543 w150MassD6Chunk0543_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0543 w150MassD6Chunk0543_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0543 w150MassD6Chunk0543_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0543 w150MassD6Chunk0543_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0544 w150MassD6Chunk0544_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0544 w150MassD6Chunk0544_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0544 w150MassD6Chunk0544_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0544 w150MassD6Chunk0544_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0544 w150MassD6Chunk0544_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627823978677857966278020379795619208643359178056657408186966912578617344⟩

theorem w150D6Packet0327_misc : w150D6Packet0327Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0327_vertices01 : sliceAll w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0327_vertices02 : sliceAll w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0327_vertices03 : sliceAll w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0327_vertices04 : sliceAll w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0327_vertices05 : sliceAll w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0327_vertices_all : sliceLedger w150D6Packet0327Packet.geometry.vertices (fastVertexTest w150D6Packet0327Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0327_vertices01, w150D6Packet0327_vertices02, w150D6Packet0327_vertices03, w150D6Packet0327_vertices04, w150D6Packet0327_vertices05] <;> decide

theorem w150D6Packet0327_vertices_all_standard : sliceLedger w150D6Packet0327Packet.geometry.vertices (w150D6Packet0327Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0327_vertices_all

theorem w150D6Packet0327_planes01 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes02 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes03 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes04 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes05 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes06 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes07 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes08 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes09 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes10 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes11 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0327_planes12 : sliceAll w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 33 1 = true := by
  decide +kernel

theorem w150D6Packet0327_planes_all : sliceLedger w150D6Packet0327Packet.geometry.planes (fun G => G.check w150D6Packet0327Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0327_planes01, w150D6Packet0327_planes02, w150D6Packet0327_planes03, w150D6Packet0327_planes04, w150D6Packet0327_planes05, w150D6Packet0327_planes06, w150D6Packet0327_planes07, w150D6Packet0327_planes08, w150D6Packet0327_planes09, w150D6Packet0327_planes10, w150D6Packet0327_planes11, w150D6Packet0327_planes12] <;> decide

theorem w150D6Packet0327_pairs01 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs02 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs03 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs04 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs05 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs06 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs07 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs08 : sliceAll (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0327_pairs_all : sliceLedger (List.range w150D6Packet0327Packet.geometry.faces.length) w150D6Packet0327Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0327_pairs01, w150D6Packet0327_pairs02, w150D6Packet0327_pairs03, w150D6Packet0327_pairs04, w150D6Packet0327_pairs05, w150D6Packet0327_pairs06, w150D6Packet0327_pairs07, w150D6Packet0327_pairs08] <;> decide

theorem w150D6Packet0327_volumes01 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes02 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes03 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes04 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes05 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes06 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes07 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes08 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes09 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes10 : sliceAll (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0327_volumes_all : sliceLedger (List.finRange w150D6Packet0327Packet.masses.length) (w150D6Packet0327Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0327_volumes01, w150D6Packet0327_volumes02, w150D6Packet0327_volumes03, w150D6Packet0327_volumes04, w150D6Packet0327_volumes05, w150D6Packet0327_volumes06, w150D6Packet0327_volumes07, w150D6Packet0327_volumes08, w150D6Packet0327_volumes09, w150D6Packet0327_volumes10] <;> decide

def w150D6Packet0327 : List (ChamberPacket 5) := [w150D6Packet0327Packet]

theorem w150D6Packet0327_checked : w150D6Packet0327.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0327_misc w150D6Packet0327_vertices_all_standard w150D6Packet0327_planes_all w150D6Packet0327_pairs_all w150D6Packet0327_volumes_all, rfl⟩

theorem w150D6Packet0327_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0327) 32651735040000000000000 202068748800 = true := by decide +kernel


end Goldbach.DS7.Finite
