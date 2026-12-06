import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part021
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0088Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11089, 12122, 12926, 13779, 14181, 15103], 22⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 1, 6, 7, 8], ![0, 13, 14, 6, 7, 8], ![0, 13, 14, 15, 7, 8], ![0, 13, 14, 15, 8, 16], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 9, 2, 3, 4], ![0, 13, 9, 10, 3, 4], ![0, 13, 9, 10, 11, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 11, 4], ![0, 17, 13, 9, 10, 11], ![0, 17, 13, 14, 10, 11], ![0, 17, 13, 14, 15, 11], ![0, 17, 18, 19, 15, 11], ![0, 17, 18, 13, 9, 11], ![0, 17, 18, 13, 15, 11]], [
      ⟨⟨![⟨111, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨111, 0⟩, ⟨175, 0⟩], ⟨198084, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 35⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 131268⟩⟩, [0, 1, 2, 3], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 142836⟩⟩, [0, 1, 2, 3], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨143, 0⟩, ⟨143, 0⟩], ⟨198084, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨111, 0⟩, ⟨0, 21⟩, ⟨0, 53⟩, ⟨143, 0⟩, ⟨143, 0⟩], ⟨198084, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 6540⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [4, 5, 6, 7], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 41⟩, ⟨17, 0⟩], ⟨0, 19620⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 41⟩, ⟨17, 0⟩], ⟨0, 19620⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨0, 15156⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 15156⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 15156⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨0, 68⟩, ⟨0, 96⟩, ⟨561, 0⟩, ⟨833, 0⟩], ⟨1071576, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 767⟩, ⟨0, 935⟩, ⟨0, 631⟩, ⟨0, 1071⟩, ⟨0, 935⟩], ⟨0, 2547540⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 527⟩], ⟨0, 1616724⟩⟩, [12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45108⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨0, 68⟩, ⟨0, 96⟩, ⟨697, 0⟩, ⟨697, 0⟩], ⟨1071576, 0⟩⟩, [13, 18], [14, 19]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 731⟩, ⟨0, 499⟩, ⟨0, 765⟩, ⟨0, 629⟩], ⟨0, 1849428⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨0, 0⟩, ⟨136, 0⟩], ⟨0, 104148⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 533⟩, ⟨0, 731⟩, ⟨0, 499⟩, ⟨0, 697⟩, ⟨0, 697⟩], ⟨0, 1849428⟩⟩, [16, 20], [17, 21]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 22⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 116352⟩⟩, [18, 19, 22], [20, 21, 23]⟩,
      ⟨⟨![⟨0, 455⟩, ⟨0, 663⟩, ⟨0, 455⟩, ⟨0, 595⟩, ⟨0, 595⟩], ⟨0, 1616724⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨68, 0⟩, ⟨68, 0⟩], ⟨0, 104148⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28368, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 45108⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [25, 28], [26, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨31248, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [11, 11, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [12, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [22, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [23, 23, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [25, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21], [22, 26, 26, 27, 27, 21, 21, 21, 21, 21, 21], [26, 26, 27, 27, 21, 21, 21, 21, 21, 21], [25, 28, 28, 21, 21, 21, 21, 21, 21], [28, 28, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21], [29, 29, 30, 30, 30], [31, 30, 30, 30], [30, 30, 30], [32, 32], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0121 w150MassD6Chunk0121_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0122 w150MassD6Chunk0122_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0123 w150MassD6Chunk0123_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275624398481114264294035345026672475135037931520⟩

theorem w150D6Packet0088_misc : w150D6Packet0088Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0088_vertices01 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0088_vertices02 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0088_vertices03 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0088_vertices04 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0088_vertices05 : sliceAll w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0088_vertices_all : sliceLedger w150D6Packet0088Packet.geometry.vertices (fastVertexTest w150D6Packet0088Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_vertices01, w150D6Packet0088_vertices02, w150D6Packet0088_vertices03, w150D6Packet0088_vertices04, w150D6Packet0088_vertices05] <;> decide

theorem w150D6Packet0088_vertices_all_standard : sliceLedger w150D6Packet0088Packet.geometry.vertices (w150D6Packet0088Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0088_vertices_all

theorem w150D6Packet0088_planes01 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes02 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes03 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes04 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes05 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes06 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes07 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes08 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes09 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes10 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes11 : sliceAll w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0088_planes_all : sliceLedger w150D6Packet0088Packet.geometry.planes (fun G => G.check w150D6Packet0088Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_planes01, w150D6Packet0088_planes02, w150D6Packet0088_planes03, w150D6Packet0088_planes04, w150D6Packet0088_planes05, w150D6Packet0088_planes06, w150D6Packet0088_planes07, w150D6Packet0088_planes08, w150D6Packet0088_planes09, w150D6Packet0088_planes10, w150D6Packet0088_planes11] <;> decide

theorem w150D6Packet0088_pairs01 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs02 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs03 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs04 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs05 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs06 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs07 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs08 : sliceAll (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0088_pairs_all : sliceLedger (List.range w150D6Packet0088Packet.geometry.faces.length) w150D6Packet0088Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_pairs01, w150D6Packet0088_pairs02, w150D6Packet0088_pairs03, w150D6Packet0088_pairs04, w150D6Packet0088_pairs05, w150D6Packet0088_pairs06, w150D6Packet0088_pairs07, w150D6Packet0088_pairs08] <;> decide

theorem w150D6Packet0088_volumes01 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes02 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes03 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes04 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes05 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes06 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes07 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes08 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes09 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes10 : sliceAll (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0088_volumes_all : sliceLedger (List.finRange w150D6Packet0088Packet.masses.length) (w150D6Packet0088Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0088_volumes01, w150D6Packet0088_volumes02, w150D6Packet0088_volumes03, w150D6Packet0088_volumes04, w150D6Packet0088_volumes05, w150D6Packet0088_volumes06, w150D6Packet0088_volumes07, w150D6Packet0088_volumes08, w150D6Packet0088_volumes09, w150D6Packet0088_volumes10] <;> decide

def w150D6Packet0088 : List (ChamberPacket 5) := [w150D6Packet0088Packet]

theorem w150D6Packet0088_checked : w150D6Packet0088.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0088_misc w150D6Packet0088_vertices_all_standard w150D6Packet0088_planes_all w150D6Packet0088_pairs_all w150D6Packet0088_volumes_all, rfl⟩

theorem w150D6Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0088) 32651735040000000000000 2556145783200 = true := by decide +kernel


end Goldbach.DS7.Finite
