import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part017
import Goldbach.DoubleSieve7Data150MassD6Part018
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0080Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12301, 12747, 13773, 15828, 16125, 19226], 25⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 5, 9], ![0, 1, 8, 3, 10, 9], ![0, 1, 8, 3, 4, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 5, 9], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 8, 5, 9], ![0, 1, 11, 8, 4, 5], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 2, 6, 4], ![0, 13, 1, 8, 3, 10], ![0, 13, 1, 8, 3, 4], ![0, 13, 1, 11, 6, 4], ![0, 13, 1, 11, 8, 4], ![0, 13, 14, 11, 6, 4], ![0, 13, 14, 11, 8, 4], ![0, 13, 14, 15, 6, 4], ![0, 13, 14, 8, 3, 10], ![0, 13, 14, 8, 3, 4], ![0, 13, 14, 16, 3, 10], ![0, 13, 14, 16, 3, 4], ![0, 13, 14, 16, 15, 4], ![0, 13, 14, 16, 17, 15], ![0, 18, 8, 3, 5, 9], ![0, 18, 8, 3, 10, 9], ![0, 18, 8, 3, 4, 5], ![0, 18, 19, 14, 17, 15], ![0, 18, 14, 8, 3, 10], ![0, 18, 14, 8, 3, 4], ![0, 18, 14, 16, 3, 10], ![0, 18, 14, 16, 3, 4], ![0, 18, 14, 16, 15, 4], ![0, 18, 14, 16, 17, 15]], [
      ⟨⟨![⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨12648, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 18⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 26⟩], ⟨0, 15252⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 8⟩], ⟨10044, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨550, 0⟩, ⟨0, 685⟩, ⟨108, 0⟩, ⟨0, 555⟩, ⟨0, 147⟩], ⟨0, 462024⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨198, 0⟩, ⟨0, 88⟩, ⟨99, 0⟩, ⟨0, 105⟩], ⟨0, 90288⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨81, 0⟩, ⟨0, 36⟩, ⟨185, 0⟩, ⟨49, 0⟩], ⟨154008, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11256, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 81⟩, ⟨36, 0⟩, ⟨0, 185⟩, ⟨0, 185⟩], ⟨0, 243768⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨236, 0⟩, ⟨0, 225⟩, ⟨100, 0⟩, ⟨0, 257⟩, ⟨0, 257⟩], ⟨0, 276024⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 5⟩], ⟨22548, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 29⟩], ⟨0, 27756⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨11, 0⟩, ⟨0, 132⟩, ⟨0, 132⟩, ⟨0, 336⟩], ⟨0, 506088⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 35⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨33, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨129444, 0⟩⟩, [16, 18], [17, 19]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 68⟩, ⟨0, 16⟩, ⟨0, 341⟩, ⟨0, 116⟩], ⟨0, 473724⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨22, 0⟩], ⟨50124, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 73⟩, ⟨5, 0⟩, ⟨0, 60⟩, ⟨0, 8⟩, ⟨0, 44⟩], ⟨0, 100248⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨0, 13⟩, ⟨156, 0⟩, ⟨0, 65⟩, ⟨88, 0⟩], ⟨147468, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 4⟩, ⟨48, 0⟩, ⟨0, 173⟩, ⟨0, 20⟩], ⟨0, 156444⟩⟩, [21, 22], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [23, 33], [24, 25, 26, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 299⟩, ⟨0, 92⟩], ⟨0, 394404⟩⟩, [24, 34], [25, 35]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨0, 68⟩], ⟨0, 291516⟩⟩, [24, 34], [26, 36]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 8⟩], ⟨0, 34296⟩⟩, [25, 35], [26, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [27, 28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [27, 28, 29], [30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [27, 28, 29], [31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [30], [31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨0, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 169⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨34, 0⟩], ⟨0, 188628⟩⟩, [31, 32], [33]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 323⟩, ⟨0, 68⟩], ⟨0, 394404⟩⟩, [31, 32], [34, 35, 36]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 23, 24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [25, 26, 27, 27, 27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 27, 27, 27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 28, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [29, 30, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [31, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [32, 33, 34, 35, 35, 35, 35, 35, 35], [33, 34, 35, 35, 35, 35, 35, 35], [34, 35, 35, 35, 35, 35, 35], [36, 36, 36, 36, 36, 36], [37, 38, 39, 39, 39], [38, 39, 39, 39], [28, 28, 28], [29, 30], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278543467883464380511458701966481937969411260416⟩

theorem w150D6Packet0080_misc : w150D6Packet0080Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0080_vertices01 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0080_vertices02 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0080_vertices03 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0080_vertices04 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0080_vertices05 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0080_vertices_all : sliceLedger w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_vertices01, w150D6Packet0080_vertices02, w150D6Packet0080_vertices03, w150D6Packet0080_vertices04, w150D6Packet0080_vertices05] <;> decide

theorem w150D6Packet0080_vertices_all_standard : sliceLedger w150D6Packet0080Packet.geometry.vertices (w150D6Packet0080Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0080_vertices_all

theorem w150D6Packet0080_planes01 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes02 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes03 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes04 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes05 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes06 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes07 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes08 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes09 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes10 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes11 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes12 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes13 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0080_planes14 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0080_planes_all : sliceLedger w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_planes01, w150D6Packet0080_planes02, w150D6Packet0080_planes03, w150D6Packet0080_planes04, w150D6Packet0080_planes05, w150D6Packet0080_planes06, w150D6Packet0080_planes07, w150D6Packet0080_planes08, w150D6Packet0080_planes09, w150D6Packet0080_planes10, w150D6Packet0080_planes11, w150D6Packet0080_planes12, w150D6Packet0080_planes13, w150D6Packet0080_planes14] <;> decide

theorem w150D6Packet0080_pairs01 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs02 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs03 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs04 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs05 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs06 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs07 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs08 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs09 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs10 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 36 1 = true := by
  decide +kernel

theorem w150D6Packet0080_pairs_all : sliceLedger (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_pairs01, w150D6Packet0080_pairs02, w150D6Packet0080_pairs03, w150D6Packet0080_pairs04, w150D6Packet0080_pairs05, w150D6Packet0080_pairs06, w150D6Packet0080_pairs07, w150D6Packet0080_pairs08, w150D6Packet0080_pairs09, w150D6Packet0080_pairs10] <;> decide

theorem w150D6Packet0080_volumes01 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes02 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes03 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes04 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes05 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes06 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes07 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes08 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes09 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes10 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes11 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes12 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes13 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0080_volumes_all : sliceLedger (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_volumes01, w150D6Packet0080_volumes02, w150D6Packet0080_volumes03, w150D6Packet0080_volumes04, w150D6Packet0080_volumes05, w150D6Packet0080_volumes06, w150D6Packet0080_volumes07, w150D6Packet0080_volumes08, w150D6Packet0080_volumes09, w150D6Packet0080_volumes10, w150D6Packet0080_volumes11, w150D6Packet0080_volumes12, w150D6Packet0080_volumes13] <;> decide

def w150D6Packet0080 : List (ChamberPacket 5) := [w150D6Packet0080Packet]

theorem w150D6Packet0080_checked : w150D6Packet0080.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0080_misc w150D6Packet0080_vertices_all_standard w150D6Packet0080_planes_all w150D6Packet0080_pairs_all w150D6Packet0080_volumes_all, rfl⟩

theorem w150D6Packet0080_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0080) 32651735040000000000000 855212144220 = true := by decide +kernel


end Goldbach.DS7.Finite
