import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7Data150MassD6Part150
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0518Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10828, 11061, 11527, 15324, 15516, 18544], 23⟩, [⟨![456, 456, 456, 672, 676, 884], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 7, 9], ![0, 1, 4, 5, 7, 10], ![0, 1, 4, 8, 11, 10], ![0, 1, 4, 8, 7, 10], ![0, 1, 6, 5, 7, 10], ![0, 1, 6, 7, 10, 12], ![0, 1, 6, 7, 9, 12], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 2, 4, 8], ![0, 13, 1, 4, 8, 11], ![0, 13, 14, 4, 8, 11], ![0, 14, 4, 5, 7, 10], ![0, 14, 4, 8, 11, 10], ![0, 14, 4, 8, 7, 10], ![0, 14, 15, 5, 7, 10], ![0, 13, 1, 2, 8, 7], ![0, 13, 1, 2, 7, 9], ![0, 13, 1, 8, 11, 10], ![0, 13, 1, 8, 7, 10], ![0, 13, 1, 7, 10, 12], ![0, 13, 1, 7, 9, 12], ![0, 13, 14, 8, 11, 10], ![0, 13, 14, 8, 7, 10], ![0, 13, 14, 15, 7, 10], ![0, 13, 16, 1, 2, 9], ![0, 13, 16, 1, 9, 12], ![0, 13, 16, 17, 1, 12], ![0, 13, 15, 7, 10, 12], ![0, 13, 15, 7, 9, 12], ![0, 13, 15, 16, 9, 12], ![0, 13, 15, 16, 17, 12], ![0, 13, 15, 16, 18, 17]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3, 6, 7, 8], [1, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨93828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨77, 0⟩, ⟨51, 0⟩], ⟨129084, 0⟩⟩, [2, 6], [3, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨49344, 0⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 77⟩, ⟨0, 51⟩], ⟨0, 129084⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19608⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨51, 0⟩], ⟨29820, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨38556, 0⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨43, 0⟩, ⟨0, 129⟩], ⟨0, 58308⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨35844, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨49224, 0⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨129, 0⟩], ⟨58308, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩], ⟨148596, 0⟩⟩, [20, 22, 23, 26, 27, 28], [21, 24, 25, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨106, 0⟩, ⟨0, 90⟩, ⟨0, 629⟩, ⟨204, 0⟩], ⟨0, 273840⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨208, 0⟩, ⟨12, 0⟩, ⟨306, 0⟩, ⟨2805, 0⟩], ⟨2252292, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 629⟩, ⟨204, 0⟩], ⟨0, 273840⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨71484, 0⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨102, 0⟩, ⟨935, 0⟩], ⟨750764, 0⟩⟩, [20, 21, 22, 23, 24, 25], [32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨0, 20⟩, ⟨176, 0⟩, ⟨715, 0⟩, ⟨1989, 0⟩], ⟨1931748, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨0, 110⟩, ⟨282, 0⟩, ⟨2193, 0⟩, ⟨2193, 0⟩], ⟨3073812, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨0, 110⟩, ⟨86, 0⟩, ⟨86, 0⟩, ⟨2193, 0⟩], ⟨1657908, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨86, 0⟩, ⟨2193, 0⟩], ⟨1657908, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 192⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩], ⟨702744, 0⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37212, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨71484, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12404, 0⟩⟩, [29, 30, 31], [32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨0, 86⟩, ⟨306, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨110, 0⟩, ⟨110, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨918, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨3025, 0⟩, ⟨8415, 0⟩], ⟨8172780, 0⟩⟩, [32, 33], [36]⟩,
      ⟨⟨![⟨698, 0⟩, ⟨220, 0⟩, ⟨0, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩], ⟨7578396, 0⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩], ⟨148596, 0⟩⟩, [34, 35], [36]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [27, 21, 21, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [21, 21, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [28, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26], [29, 30, 31, 31, 31, 21, 21, 21, 21, 21], [30, 31, 31, 31, 21, 21, 21, 21, 21], [31, 31, 31, 21, 21, 21, 21, 21], [32, 33, 34, 34, 34, 34, 34], [33, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34], [35, 36, 36, 37], [36, 36, 37], [38, 39], [39], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0894 w150MassD6Chunk0894_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0895 w150MassD6Chunk0895_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0896 w150MassD6Chunk0896_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0897 w150MassD6Chunk0897_checked ⟨3, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226208778707814762718839961936634174736399010365440⟩

theorem w150D6Packet0518_misc : w150D6Packet0518Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0518_vertices01 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0518_vertices02 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0518_vertices03 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0518_vertices04 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0518_vertices05 : sliceAll w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0518_vertices_all : sliceLedger w150D6Packet0518Packet.geometry.vertices (fastVertexTest w150D6Packet0518Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_vertices01, w150D6Packet0518_vertices02, w150D6Packet0518_vertices03, w150D6Packet0518_vertices04, w150D6Packet0518_vertices05] <;> decide

theorem w150D6Packet0518_vertices_all_standard : sliceLedger w150D6Packet0518Packet.geometry.vertices (w150D6Packet0518Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0518_vertices_all

theorem w150D6Packet0518_planes01 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes02 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes03 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes04 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes05 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes06 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes07 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes08 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes09 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes10 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes11 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes12 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes13 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0518_planes14 : sliceAll w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0518_planes_all : sliceLedger w150D6Packet0518Packet.geometry.planes (fun G => G.check w150D6Packet0518Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_planes01, w150D6Packet0518_planes02, w150D6Packet0518_planes03, w150D6Packet0518_planes04, w150D6Packet0518_planes05, w150D6Packet0518_planes06, w150D6Packet0518_planes07, w150D6Packet0518_planes08, w150D6Packet0518_planes09, w150D6Packet0518_planes10, w150D6Packet0518_planes11, w150D6Packet0518_planes12, w150D6Packet0518_planes13, w150D6Packet0518_planes14] <;> decide

theorem w150D6Packet0518_pairs01 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs02 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs03 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs04 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs05 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs06 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs07 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs08 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs09 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs10 : sliceAll (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 36 1 = true := by
  decide +kernel

theorem w150D6Packet0518_pairs_all : sliceLedger (List.range w150D6Packet0518Packet.geometry.faces.length) w150D6Packet0518Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_pairs01, w150D6Packet0518_pairs02, w150D6Packet0518_pairs03, w150D6Packet0518_pairs04, w150D6Packet0518_pairs05, w150D6Packet0518_pairs06, w150D6Packet0518_pairs07, w150D6Packet0518_pairs08, w150D6Packet0518_pairs09, w150D6Packet0518_pairs10] <;> decide

theorem w150D6Packet0518_volumes01 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes02 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes03 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes04 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes05 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes06 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes07 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes08 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes09 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes10 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes11 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes12 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes13 : sliceAll (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0518_volumes_all : sliceLedger (List.finRange w150D6Packet0518Packet.masses.length) (w150D6Packet0518Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0518_volumes01, w150D6Packet0518_volumes02, w150D6Packet0518_volumes03, w150D6Packet0518_volumes04, w150D6Packet0518_volumes05, w150D6Packet0518_volumes06, w150D6Packet0518_volumes07, w150D6Packet0518_volumes08, w150D6Packet0518_volumes09, w150D6Packet0518_volumes10, w150D6Packet0518_volumes11, w150D6Packet0518_volumes12, w150D6Packet0518_volumes13] <;> decide

def w150D6Packet0518 : List (ChamberPacket 5) := [w150D6Packet0518Packet]

theorem w150D6Packet0518_checked : w150D6Packet0518.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0518_misc w150D6Packet0518_vertices_all_standard w150D6Packet0518_planes_all w150D6Packet0518_pairs_all w150D6Packet0518_volumes_all, rfl⟩

theorem w150D6Packet0518_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0518) 32651735040000000000000 59356684800 = true := by decide +kernel


end Goldbach.DS7.Finite
