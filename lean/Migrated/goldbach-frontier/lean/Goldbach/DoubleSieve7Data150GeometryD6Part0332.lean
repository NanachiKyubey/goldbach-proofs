import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part095
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0332Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10838, 12288, 12338, 12378, 14832, 16526], 22⟩, [⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 6, 4, 8], ![0, 1, 3, 9, 10, 11], ![0, 1, 3, 4, 5, 11], ![0, 1, 3, 4, 10, 11], ![0, 1, 12, 6, 3, 4], ![0, 1, 12, 6, 7, 8], ![0, 1, 12, 6, 4, 8], ![0, 1, 12, 3, 4, 10], ![0, 1, 12, 3, 9, 10], ![0, 1, 12, 13, 7, 8], ![0, 1, 12, 13, 14, 8], ![0, 1, 12, 4, 14, 8], ![0, 1, 12, 4, 10, 14], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 8], ![0, 15, 2, 6, 4, 8], ![0, 15, 16, 2, 4, 5], ![0, 15, 16, 2, 4, 8], ![0, 15, 16, 17, 2, 8], ![0, 15, 16, 3, 4, 5], ![0, 16, 3, 9, 10, 11], ![0, 16, 3, 4, 5, 11], ![0, 16, 3, 4, 10, 11], ![0, 16, 18, 9, 10, 11], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 2, 4, 8], ![0, 16, 1, 4, 5, 11], ![0, 16, 1, 4, 10, 11], ![0, 16, 1, 4, 14, 8], ![0, 16, 1, 4, 10, 14], ![0, 16, 19, 1, 2, 8], ![0, 16, 19, 1, 14, 8], ![0, 16, 19, 17, 2, 8], ![0, 16, 18, 1, 10, 11], ![0, 16, 18, 1, 10, 14], ![0, 16, 18, 19, 1, 14]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨98, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨114630, 0⟩⟩, [0, 16], [1, 2, 3, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 35388⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1686, 0⟩⟩, [0, 1, 2, 3, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 49⟩], ⟨0, 85968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 23256⟩⟩, [1, 7, 17], [2, 8, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1824⟩⟩, [1, 7, 17], [3, 9, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2, 8, 12, 13, 18], [3, 9, 14, 15, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨64, 0⟩, ⟨32, 0⟩, ⟨49, 0⟩], ⟨85968, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1128⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [7, 8, 9], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 32⟩, ⟨32, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4080⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10512, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 216⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30672⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 149⟩, ⟨0, 145⟩, ⟨0, 98⟩], ⟨0, 229260⟩⟩, [16, 17, 18, 19], [23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 30892⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 149⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [20, 28], [21, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 149⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 244164⟩⟩, [20, 21, 28, 29, 30, 31, 32, 33], [22, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨149, 0⟩, ⟨149, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨244164, 0⟩⟩, [20, 21, 22], [23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨147, 0⟩], ⟨92676, 0⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 147⟩], ⟨0, 151824⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 43⟩, ⟨0, 147⟩], ⟨0, 92676⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [28, 29, 32, 34, 35, 36], [30, 31, 33, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 7404⟩⟩, [28, 29, 30], [31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 7404⟩⟩, [28, 29, 30, 31, 32, 33], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [30, 31, 37], [32, 33, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨0, 90⟩], ⟨0, 51912⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨90, 0⟩], ⟨51912, 0⟩⟩, [34, 35], [36]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 49⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [37, 38], [39]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [17, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [18, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [6, 7, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [8, 5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [5, 5, 5, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [22, 29, 29, 30, 30, 23, 23, 23, 31, 31, 31], [29, 29, 30, 30, 23, 23, 23, 31, 31, 31], [30, 32, 32, 23, 23, 23, 31, 31, 31], [32, 32, 23, 23, 23, 31, 31, 31], [29, 23, 23, 23, 31, 31, 31], [23, 23, 23, 31, 31, 31], [33, 34, 29, 29, 29], [34, 29, 29, 29], [29, 29, 29], [32, 35], [35], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0567 w150MassD6Chunk0567_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0568 w150MassD6Chunk0568_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043675097276169184564287253477952556836979736576⟩

theorem w150D6Packet0332_misc : w150D6Packet0332Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0332_vertices01 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0332_vertices02 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0332_vertices03 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0332_vertices04 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0332_vertices05 : sliceAll w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0332_vertices_all : sliceLedger w150D6Packet0332Packet.geometry.vertices (fastVertexTest w150D6Packet0332Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_vertices01, w150D6Packet0332_vertices02, w150D6Packet0332_vertices03, w150D6Packet0332_vertices04, w150D6Packet0332_vertices05] <;> decide

theorem w150D6Packet0332_vertices_all_standard : sliceLedger w150D6Packet0332Packet.geometry.vertices (w150D6Packet0332Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0332_vertices_all

theorem w150D6Packet0332_planes01 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes02 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes03 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes04 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes05 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes06 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes07 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes08 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes09 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes10 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes11 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes12 : sliceAll w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0332_planes_all : sliceLedger w150D6Packet0332Packet.geometry.planes (fun G => G.check w150D6Packet0332Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_planes01, w150D6Packet0332_planes02, w150D6Packet0332_planes03, w150D6Packet0332_planes04, w150D6Packet0332_planes05, w150D6Packet0332_planes06, w150D6Packet0332_planes07, w150D6Packet0332_planes08, w150D6Packet0332_planes09, w150D6Packet0332_planes10, w150D6Packet0332_planes11, w150D6Packet0332_planes12] <;> decide

theorem w150D6Packet0332_pairs01 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs02 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs03 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs04 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs05 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs06 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs07 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs08 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs09 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs10 : sliceAll (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0332_pairs_all : sliceLedger (List.range w150D6Packet0332Packet.geometry.faces.length) w150D6Packet0332Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_pairs01, w150D6Packet0332_pairs02, w150D6Packet0332_pairs03, w150D6Packet0332_pairs04, w150D6Packet0332_pairs05, w150D6Packet0332_pairs06, w150D6Packet0332_pairs07, w150D6Packet0332_pairs08, w150D6Packet0332_pairs09, w150D6Packet0332_pairs10] <;> decide

theorem w150D6Packet0332_volumes01 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes02 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes03 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes04 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes05 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes06 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes07 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes08 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes09 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes10 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes11 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes12 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes13 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes14 : sliceAll (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0332_volumes_all : sliceLedger (List.finRange w150D6Packet0332Packet.masses.length) (w150D6Packet0332Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0332_volumes01, w150D6Packet0332_volumes02, w150D6Packet0332_volumes03, w150D6Packet0332_volumes04, w150D6Packet0332_volumes05, w150D6Packet0332_volumes06, w150D6Packet0332_volumes07, w150D6Packet0332_volumes08, w150D6Packet0332_volumes09, w150D6Packet0332_volumes10, w150D6Packet0332_volumes11, w150D6Packet0332_volumes12, w150D6Packet0332_volumes13, w150D6Packet0332_volumes14] <;> decide

def w150D6Packet0332 : List (ChamberPacket 5) := [w150D6Packet0332Packet]

theorem w150D6Packet0332_checked : w150D6Packet0332.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0332_misc w150D6Packet0332_vertices_all_standard w150D6Packet0332_planes_all w150D6Packet0332_pairs_all w150D6Packet0332_volumes_all, rfl⟩

theorem w150D6Packet0332_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0332) 32651735040000000000000 1759545600 = true := by decide +kernel


end Goldbach.DS7.Finite
