import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part109
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0367Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9334, 10140, 10668, 12260, 13480, 16118], 20⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 10, 11, 1, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 13, 12, 8], ![0, 9, 14, 13, 12, 8], ![0, 15, 1, 2, 3, 4], ![0, 15, 1, 2, 4, 7], ![0, 15, 1, 8, 2, 7], ![0, 15, 16, 1, 3, 4], ![0, 15, 16, 10, 11, 1], ![0, 15, 16, 17, 1, 4], ![0, 15, 16, 17, 11, 1], ![0, 15, 10, 11, 1, 8], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 13, 12, 8], ![0, 15, 17, 1, 4, 7], ![0, 15, 17, 1, 8, 7], ![0, 15, 17, 11, 1, 8], ![0, 15, 17, 11, 12, 8], ![0, 15, 17, 18, 8, 7], ![0, 15, 17, 18, 12, 8], ![0, 19, 8, 2, 7, 6], ![0, 19, 14, 13, 12, 8], ![0, 19, 15, 8, 2, 7], ![0, 19, 15, 13, 12, 8], ![0, 19, 15, 18, 8, 7], ![0, 19, 15, 18, 12, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨30, 0⟩], ⟨1188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4], [5, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨30, 0⟩], ⟨3012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 228⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 53724⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩, ⟨795, 0⟩], ⟨564204, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩, ⟨795, 0⟩], ⟨533196, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 53⟩], ⟨0, 57048⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 92256⟩⟩, [8, 9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 91344⟩⟩, [8, 9, 10], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [11], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨848, 0⟩], ⟨613500, 0⟩⟩, [11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39900, 0⟩⟩, [11, 12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨24900, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 799⟩, ⟨64, 0⟩, ⟨0, 803⟩, ⟨1696, 0⟩], ⟨297372, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 799⟩, ⟨64, 0⟩, ⟨0, 803⟩, ⟨1696, 0⟩], ⟨0, 82476⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨114600, 0⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 235⟩, ⟨20, 0⟩, ⟨0, 269⟩, ⟨530, 0⟩], ⟨76476, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 96816⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨106, 0⟩], ⟨22884, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨188, 0⟩, ⟨188, 0⟩, ⟨86, 0⟩, ⟨290, 0⟩, ⟨2279, 0⟩], ⟨1943364, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [22, 28], [23, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [24], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 199248⟩⟩, [25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54180⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [26], [28, 29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨76524, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [4, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [20, 20, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [22, 23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [27, 28, 28, 15, 15, 15, 15, 15, 15], [28, 28, 15, 15, 15, 15, 15, 15], [29, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [30, 31, 31, 31, 31], [32, 32, 32, 32], [33, 34, 34], [35, 35], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0652 w150MassD6Chunk0652_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0653 w150MassD6Chunk0653_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660614322885869807150437051376640176211265894034955795712189953911281881098961813504⟩

theorem w150D6Packet0367_misc : w150D6Packet0367Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0367_vertices01 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0367_vertices02 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0367_vertices03 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0367_vertices04 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0367_vertices05 : sliceAll w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0367_vertices_all : sliceLedger w150D6Packet0367Packet.geometry.vertices (fastVertexTest w150D6Packet0367Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_vertices01, w150D6Packet0367_vertices02, w150D6Packet0367_vertices03, w150D6Packet0367_vertices04, w150D6Packet0367_vertices05] <;> decide

theorem w150D6Packet0367_vertices_all_standard : sliceLedger w150D6Packet0367Packet.geometry.vertices (w150D6Packet0367Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0367_vertices_all

theorem w150D6Packet0367_planes01 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes02 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes03 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes04 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes05 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes06 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes07 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes08 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes09 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes10 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes11 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes12 : sliceAll w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0367_planes_all : sliceLedger w150D6Packet0367Packet.geometry.planes (fun G => G.check w150D6Packet0367Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_planes01, w150D6Packet0367_planes02, w150D6Packet0367_planes03, w150D6Packet0367_planes04, w150D6Packet0367_planes05, w150D6Packet0367_planes06, w150D6Packet0367_planes07, w150D6Packet0367_planes08, w150D6Packet0367_planes09, w150D6Packet0367_planes10, w150D6Packet0367_planes11, w150D6Packet0367_planes12] <;> decide

theorem w150D6Packet0367_pairs01 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs02 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs03 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs04 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs05 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs06 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs07 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs08 : sliceAll (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0367_pairs_all : sliceLedger (List.range w150D6Packet0367Packet.geometry.faces.length) w150D6Packet0367Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_pairs01, w150D6Packet0367_pairs02, w150D6Packet0367_pairs03, w150D6Packet0367_pairs04, w150D6Packet0367_pairs05, w150D6Packet0367_pairs06, w150D6Packet0367_pairs07, w150D6Packet0367_pairs08] <;> decide

theorem w150D6Packet0367_volumes01 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes02 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes03 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes04 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes05 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes06 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes07 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes08 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes09 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes10 : sliceAll (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0367_volumes_all : sliceLedger (List.finRange w150D6Packet0367Packet.masses.length) (w150D6Packet0367Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0367_volumes01, w150D6Packet0367_volumes02, w150D6Packet0367_volumes03, w150D6Packet0367_volumes04, w150D6Packet0367_volumes05, w150D6Packet0367_volumes06, w150D6Packet0367_volumes07, w150D6Packet0367_volumes08, w150D6Packet0367_volumes09, w150D6Packet0367_volumes10] <;> decide

def w150D6Packet0367 : List (ChamberPacket 5) := [w150D6Packet0367Packet]

theorem w150D6Packet0367_checked : w150D6Packet0367.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0367_misc w150D6Packet0367_vertices_all_standard w150D6Packet0367_planes_all w150D6Packet0367_pairs_all w150D6Packet0367_volumes_all, rfl⟩

theorem w150D6Packet0367_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0367) 32651735040000000000000 164364307200 = true := by decide +kernel


end Goldbach.DS7.Finite
