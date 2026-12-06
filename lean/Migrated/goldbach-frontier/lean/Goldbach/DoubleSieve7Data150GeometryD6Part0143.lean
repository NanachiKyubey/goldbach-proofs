import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part035
import Goldbach.DoubleSieve7Data150MassD6Part036
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0143Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10012, 10735, 11137, 11744, 12522, 15850], 20⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 4, 7], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 4, 7], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 10, 4, 7], ![0, 1, 8, 10, 9, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 10, 4, 5], ![0, 1, 8, 10, 11, 5], ![0, 2, 12, 3, 4, 5], ![0, 2, 13, 6, 4, 5], ![0, 2, 13, 6, 4, 7], ![0, 2, 13, 12, 4, 5], ![0, 2, 13, 14, 6, 7], ![0, 15, 1, 2, 6, 7], ![0, 15, 1, 9, 2, 7], ![0, 15, 2, 14, 6, 7], ![0, 16, 1, 6, 4, 5], ![0, 16, 1, 6, 4, 7], ![0, 16, 1, 10, 4, 7], ![0, 16, 1, 10, 9, 7], ![0, 16, 1, 10, 4, 5], ![0, 16, 1, 10, 11, 5], ![0, 16, 13, 6, 4, 5], ![0, 16, 13, 6, 4, 7], ![0, 16, 13, 12, 4, 5], ![0, 16, 13, 14, 6, 7], ![0, 16, 17, 1, 6, 5], ![0, 16, 17, 1, 11, 5], ![0, 16, 17, 13, 6, 5], ![0, 16, 17, 13, 12, 5], ![0, 16, 17, 18, 13, 12], ![0, 16, 15, 1, 6, 7], ![0, 16, 15, 1, 9, 7], ![0, 16, 15, 14, 6, 7]], [
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨44640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2, 16, 19, 20, 34], [3, 4, 5, 6, 7, 17, 21, 22, 35]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 52860⟩⟩, [0, 1, 2, 19, 20], [8, 9, 10, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 19, 20, 21, 22, 23, 24, 34, 35], [11, 12, 13, 14, 15, 18, 25, 26, 27, 28, 36]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [15, 16, 17, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 8220⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨27900, 0⟩⟩, [1, 12], [2, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 25⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 24402⟩⟩, [3, 4], [6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 43374⟩⟩, [3, 4, 5, 6, 7, 21, 22], [8, 9, 10, 23, 24]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 26⟩, ⟨0, 29⟩], ⟨0, 81168⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨26, 0⟩, ⟨8, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨43374, 0⟩⟩, [6, 21], [7, 22]⟩,
      ⟨⟨![⟨0, 309⟩, ⟨0, 646⟩, ⟨0, 918⟩, ⟨0, 598⟩, ⟨0, 493⟩], ⟨0, 1672680⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 299⟩, ⟨0, 323⟩, ⟨0, 459⟩, ⟨0, 299⟩, ⟨0, 391⟩], ⟨0, 997602⟩⟩, [9, 23], [10, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 26172⟩⟩, [11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [11, 12, 13, 14, 15], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨56520, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 36432⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨36120, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 27192⟩⟩, [19, 20, 21, 22, 23, 24], [29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨46164, 0⟩⟩, [19, 20, 21, 22, 23, 24], [34, 35, 36]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨21, 0⟩, ⟨12, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨49608, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨18, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨34812, 0⟩⟩, [25, 26], [27]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨59652, 0⟩⟩, [25, 26], [28]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 40680⟩⟩, [25, 26, 27, 28], [29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨2328, 0⟩⟩, [25, 26, 27, 28], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨117, 0⟩, ⟨0, 117⟩, ⟨0, 68⟩, ⟨36, 0⟩], ⟨0, 54936⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨15066, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨20646, 0⟩⟩, [29, 30], [33]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨31656, 0⟩⟩, [29, 30, 31, 32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨12, 0⟩, ⟨57, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨60822, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨18414, 0⟩⟩, [31, 32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 10, 10, 10, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 10, 10, 10, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [6, 18, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [1, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 1, 1, 2, 2, 3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [1, 1, 2, 2, 3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [12, 10, 10, 3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [10, 10, 3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [14, 3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [3, 3, 3, 3, 22, 22, 22, 22, 22, 23, 23, 23], [24, 25, 26, 27, 27, 27, 27, 27, 28, 28, 28], [25, 26, 27, 27, 27, 27, 27, 28, 28, 28], [29, 27, 27, 27, 27, 27, 28, 28, 28], [27, 27, 27, 27, 27, 28, 28, 28], [30, 31, 31, 32, 33, 33, 33], [31, 31, 32, 33, 33, 33], [34, 35, 33, 33, 33], [35, 33, 33, 33], [33, 33, 33], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0209 w150MassD6Chunk0209_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0210 w150MassD6Chunk0210_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574190279515125465387266367910869853311293910605984461488128⟩

theorem w150D6Packet0143_misc : w150D6Packet0143Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0143_vertices01 : sliceAll w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0143_vertices02 : sliceAll w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0143_vertices03 : sliceAll w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0143_vertices04 : sliceAll w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0143_vertices05 : sliceAll w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0143_vertices_all : sliceLedger w150D6Packet0143Packet.geometry.vertices (fastVertexTest w150D6Packet0143Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0143_vertices01, w150D6Packet0143_vertices02, w150D6Packet0143_vertices03, w150D6Packet0143_vertices04, w150D6Packet0143_vertices05] <;> decide

theorem w150D6Packet0143_vertices_all_standard : sliceLedger w150D6Packet0143Packet.geometry.vertices (w150D6Packet0143Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0143_vertices_all

theorem w150D6Packet0143_planes01 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes02 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes03 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes04 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes05 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes06 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes07 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes08 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes09 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes10 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes11 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes12 : sliceAll w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0143_planes_all : sliceLedger w150D6Packet0143Packet.geometry.planes (fun G => G.check w150D6Packet0143Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0143_planes01, w150D6Packet0143_planes02, w150D6Packet0143_planes03, w150D6Packet0143_planes04, w150D6Packet0143_planes05, w150D6Packet0143_planes06, w150D6Packet0143_planes07, w150D6Packet0143_planes08, w150D6Packet0143_planes09, w150D6Packet0143_planes10, w150D6Packet0143_planes11, w150D6Packet0143_planes12] <;> decide

theorem w150D6Packet0143_pairs01 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs02 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs03 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs04 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs05 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs06 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs07 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs08 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs09 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs10 : sliceAll (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 36 1 = true := by
  decide +kernel

theorem w150D6Packet0143_pairs_all : sliceLedger (List.range w150D6Packet0143Packet.geometry.faces.length) w150D6Packet0143Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0143_pairs01, w150D6Packet0143_pairs02, w150D6Packet0143_pairs03, w150D6Packet0143_pairs04, w150D6Packet0143_pairs05, w150D6Packet0143_pairs06, w150D6Packet0143_pairs07, w150D6Packet0143_pairs08, w150D6Packet0143_pairs09, w150D6Packet0143_pairs10] <;> decide

theorem w150D6Packet0143_volumes01 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes02 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes03 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes04 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes05 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes06 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes07 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes08 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes09 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes10 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes11 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes12 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes13 : sliceAll (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0143_volumes_all : sliceLedger (List.finRange w150D6Packet0143Packet.masses.length) (w150D6Packet0143Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0143_volumes01, w150D6Packet0143_volumes02, w150D6Packet0143_volumes03, w150D6Packet0143_volumes04, w150D6Packet0143_volumes05, w150D6Packet0143_volumes06, w150D6Packet0143_volumes07, w150D6Packet0143_volumes08, w150D6Packet0143_volumes09, w150D6Packet0143_volumes10, w150D6Packet0143_volumes11, w150D6Packet0143_volumes12, w150D6Packet0143_volumes13] <;> decide

def w150D6Packet0143 : List (ChamberPacket 5) := [w150D6Packet0143Packet]

theorem w150D6Packet0143_checked : w150D6Packet0143.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0143_misc w150D6Packet0143_vertices_all_standard w150D6Packet0143_planes_all w150D6Packet0143_pairs_all w150D6Packet0143_volumes_all, rfl⟩

theorem w150D6Packet0143_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0143) 32651735040000000000000 816115159800 = true := by decide +kernel


end Goldbach.DS7.Finite
