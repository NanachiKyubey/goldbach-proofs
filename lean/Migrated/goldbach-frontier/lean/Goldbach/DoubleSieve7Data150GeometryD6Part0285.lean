import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part079
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0285Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9342, 10140, 10764, 12324, 13320, 16110], 20⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 1, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 13, 12, 8], ![0, 9, 14, 13, 12, 8], ![0, 15, 1, 2, 3, 6], ![0, 15, 1, 2, 7, 6], ![0, 15, 1, 8, 7, 6], ![0, 15, 16, 1, 2, 3], ![0, 15, 16, 10, 11, 1], ![0, 15, 16, 17, 1, 3], ![0, 15, 16, 17, 11, 1], ![0, 15, 10, 11, 1, 8], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 13, 12, 8], ![0, 15, 17, 1, 3, 6], ![0, 15, 17, 1, 8, 6], ![0, 15, 17, 11, 1, 8], ![0, 15, 17, 11, 12, 8], ![0, 15, 17, 18, 8, 6], ![0, 15, 17, 18, 12, 8], ![0, 19, 8, 7, 6, 5], ![0, 19, 14, 13, 12, 8], ![0, 19, 15, 8, 7, 6], ![0, 19, 15, 13, 12, 8], ![0, 19, 15, 18, 8, 6], ![0, 19, 15, 18, 12, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨9, 0⟩], ⟨0, 18000⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨9, 0⟩], ⟨0, 21648⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10392⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4], [5, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4716, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨5592, 0⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨255, 0⟩, ⟨60, 0⟩, ⟨315, 0⟩, ⟨570, 0⟩], ⟨704292, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 8⟩, ⟨247, 0⟩], ⟨157368, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32628⟩⟩, [8, 9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32172⟩⟩, [8, 9, 10], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16236⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [11], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨285, 0⟩], ⟨229644, 0⟩⟩, [11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16848, 0⟩⟩, [11, 12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23076, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 255⟩, ⟨30, 0⟩, ⟨0, 259⟩, ⟨285, 0⟩], ⟨0, 73908⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 255⟩, ⟨0, 255⟩, ⟨30, 0⟩, ⟨0, 259⟩, ⟨285, 0⟩], ⟨0, 197940⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨39924, 0⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 195⟩, ⟨26, 0⟩, ⟨0, 263⟩, ⟨247, 0⟩], ⟨0, 103500⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 35820⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨0, 2124⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨26, 0⟩, ⟨94, 0⟩, ⟨247, 0⟩], ⟨294912, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 28], [23, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [24], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 65148⟩⟩, [25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [26], [28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨24900, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [20, 20, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [22, 23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [27, 28, 28, 15, 15, 15, 15, 15, 15], [28, 28, 15, 15, 15, 15, 15, 15], [29, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [30, 31, 31, 31, 31], [32, 32, 32, 32], [33, 34, 34], [35, 35], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751614318447910406605404916924288871985406711116119090683234995929088⟩

theorem w150D6Packet0285_misc : w150D6Packet0285Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0285_vertices01 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0285_vertices02 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0285_vertices03 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0285_vertices04 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0285_vertices05 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0285_vertices_all : sliceLedger w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_vertices01, w150D6Packet0285_vertices02, w150D6Packet0285_vertices03, w150D6Packet0285_vertices04, w150D6Packet0285_vertices05] <;> decide

theorem w150D6Packet0285_vertices_all_standard : sliceLedger w150D6Packet0285Packet.geometry.vertices (w150D6Packet0285Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0285_vertices_all

theorem w150D6Packet0285_planes01 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes02 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes03 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes04 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes05 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes06 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes07 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes08 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes09 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes10 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes11 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes12 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0285_planes_all : sliceLedger w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_planes01, w150D6Packet0285_planes02, w150D6Packet0285_planes03, w150D6Packet0285_planes04, w150D6Packet0285_planes05, w150D6Packet0285_planes06, w150D6Packet0285_planes07, w150D6Packet0285_planes08, w150D6Packet0285_planes09, w150D6Packet0285_planes10, w150D6Packet0285_planes11, w150D6Packet0285_planes12] <;> decide

theorem w150D6Packet0285_pairs01 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs02 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs03 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs04 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs05 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs06 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs07 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs08 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0285_pairs_all : sliceLedger (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_pairs01, w150D6Packet0285_pairs02, w150D6Packet0285_pairs03, w150D6Packet0285_pairs04, w150D6Packet0285_pairs05, w150D6Packet0285_pairs06, w150D6Packet0285_pairs07, w150D6Packet0285_pairs08] <;> decide

theorem w150D6Packet0285_volumes01 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes02 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes03 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes04 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes05 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes06 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes07 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes08 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes09 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes10 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0285_volumes_all : sliceLedger (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_volumes01, w150D6Packet0285_volumes02, w150D6Packet0285_volumes03, w150D6Packet0285_volumes04, w150D6Packet0285_volumes05, w150D6Packet0285_volumes06, w150D6Packet0285_volumes07, w150D6Packet0285_volumes08, w150D6Packet0285_volumes09, w150D6Packet0285_volumes10] <;> decide

def w150D6Packet0285 : List (ChamberPacket 5) := [w150D6Packet0285Packet]

theorem w150D6Packet0285_checked : w150D6Packet0285.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0285_misc w150D6Packet0285_vertices_all_standard w150D6Packet0285_planes_all w150D6Packet0285_pairs_all w150D6Packet0285_volumes_all, rfl⟩

theorem w150D6Packet0285_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0285) 32651735040000000000000 780559545600 = true := by decide +kernel


end Goldbach.DS7.Finite
