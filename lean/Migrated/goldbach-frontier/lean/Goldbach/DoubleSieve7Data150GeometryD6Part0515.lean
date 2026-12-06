import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0515Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8786, 8822, 12448, 12656, 12808, 12880], 19⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 3, 5, 7], ![0, 1, 2, 3, 8, 7], ![0, 1, 2, 4, 5, 9], ![0, 1, 2, 5, 10, 9], ![0, 1, 2, 5, 7, 10], ![0, 1, 2, 8, 7, 10], ![0, 1, 2, 8, 11, 10], ![0, 12, 1, 3, 4, 5], ![0, 12, 1, 3, 6, 4], ![0, 12, 1, 4, 5, 9], ![0, 12, 13, 4, 5, 9], ![0, 12, 14, 1, 3, 5], ![0, 12, 14, 1, 5, 9], ![0, 12, 14, 13, 5, 9], ![0, 15, 2, 4, 5, 9], ![0, 15, 2, 5, 10, 9], ![0, 15, 2, 5, 7, 10], ![0, 15, 13, 4, 5, 9], ![0, 16, 1, 3, 5, 7], ![0, 16, 1, 3, 8, 7], ![0, 16, 1, 5, 10, 9], ![0, 16, 1, 5, 7, 10], ![0, 16, 1, 8, 7, 10], ![0, 16, 1, 8, 11, 10], ![0, 16, 14, 1, 3, 5], ![0, 16, 14, 1, 5, 9], ![0, 16, 14, 13, 5, 9], ![0, 16, 17, 1, 10, 9], ![0, 16, 17, 1, 11, 10], ![0, 16, 17, 15, 14, 13], ![0, 16, 17, 15, 18, 14], ![0, 16, 17, 15, 10, 9], ![0, 16, 17, 15, 13, 9], ![0, 16, 17, 14, 1, 9], ![0, 16, 17, 14, 13, 9], ![0, 16, 15, 5, 10, 9], ![0, 16, 15, 5, 7, 10], ![0, 16, 15, 13, 5, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2892, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 4, 16], [2, 3, 5, 6, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5880, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [0, 1, 2, 3, 20, 21], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨1584, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 1548⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [2, 4, 5, 6], [3, 7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 10596⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2012, 0⟩⟩, [7, 24], [8, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1308, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨7464, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨7464, 0⟩⟩, [9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨12, 0⟩⟩, [9, 10, 11, 20, 21, 22, 23, 24, 25, 29, 30], [13, 14, 15, 26, 27, 28, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [9, 10, 11, 12, 13, 14, 15, 26, 27, 28], [16, 17, 18, 19, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1560⟩⟩, [9, 10, 11, 12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 7392⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨7428, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨7428, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 6⟩], ⟨3396, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 6036⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨636, 0⟩⟩, [20, 22, 23, 29], [21, 24, 25, 30]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 6⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨2784, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨1376, 0⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨1392, 0⟩⟩, [20, 21, 22, 23, 24, 25, 29, 30], [33, 34, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨12, 0⟩, ⟨0, 10⟩, ⟨0, 6⟩], ⟨0, 2856⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨2748, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨2748, 0⟩⟩, [26, 27, 35], [28, 36]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1364, 0⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨688, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 2736⟩⟩, [29, 30, 31, 32, 33, 34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨4764, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 2736⟩⟩, [31, 32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 1364⟩⟩, [31, 32], [35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩, ⟨0, 3⟩], ⟨0, 1320⟩⟩, [33, 37, 38], [34, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 1356⟩⟩, [33, 34], [35, 36]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨3, 0⟩], ⟨1320, 0⟩⟩, [37], [38]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 7, 7, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 7, 7, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 12, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [11, 12, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [12, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 16, 16, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 18, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 1, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 23, 3, 3, 13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [23, 23, 3, 3, 13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [26, 22, 22, 13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [22, 22, 13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [9, 13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [13, 13, 13, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25], [27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 14, 14, 14], [28, 29, 29, 29, 29, 29, 29, 29, 29, 14, 14, 14], [29, 29, 29, 29, 29, 29, 29, 29, 14, 14, 14], [22, 30, 30, 25, 25, 13, 13, 31, 31, 31], [30, 30, 25, 25, 13, 13, 31, 31, 31], [32, 33, 33, 34, 34, 31, 31, 31], [33, 33, 34, 34, 31, 31, 31], [35, 36, 36, 31, 31, 31], [36, 36, 31, 31, 31], [28, 31, 31, 31], [31, 31, 31], [37, 35], [35], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨56, by decide⟩],
    161390602950985728260058146049082151750769070062917987821160376940464995663256598318678667654187174613222392121633275904⟩

theorem w150D6Packet0515_misc : w150D6Packet0515Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0515_vertices01 : sliceAll w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0515_vertices02 : sliceAll w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0515_vertices03 : sliceAll w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0515_vertices04 : sliceAll w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0515_vertices05 : sliceAll w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0515_vertices_all : sliceLedger w150D6Packet0515Packet.geometry.vertices (fastVertexTest w150D6Packet0515Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0515_vertices01, w150D6Packet0515_vertices02, w150D6Packet0515_vertices03, w150D6Packet0515_vertices04, w150D6Packet0515_vertices05] <;> decide

theorem w150D6Packet0515_vertices_all_standard : sliceLedger w150D6Packet0515Packet.geometry.vertices (w150D6Packet0515Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0515_vertices_all

theorem w150D6Packet0515_planes01 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes02 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes03 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes04 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes05 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes06 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes07 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes08 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes09 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes10 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes11 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes12 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0515_planes13 : sliceAll w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 36 2 = true := by
  decide +kernel

theorem w150D6Packet0515_planes_all : sliceLedger w150D6Packet0515Packet.geometry.planes (fun G => G.check w150D6Packet0515Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0515_planes01, w150D6Packet0515_planes02, w150D6Packet0515_planes03, w150D6Packet0515_planes04, w150D6Packet0515_planes05, w150D6Packet0515_planes06, w150D6Packet0515_planes07, w150D6Packet0515_planes08, w150D6Packet0515_planes09, w150D6Packet0515_planes10, w150D6Packet0515_planes11, w150D6Packet0515_planes12, w150D6Packet0515_planes13] <;> decide

theorem w150D6Packet0515_pairs01 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs02 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs03 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs04 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs05 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs06 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs07 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs08 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs09 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs10 : sliceAll (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0515_pairs_all : sliceLedger (List.range w150D6Packet0515Packet.geometry.faces.length) w150D6Packet0515Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0515_pairs01, w150D6Packet0515_pairs02, w150D6Packet0515_pairs03, w150D6Packet0515_pairs04, w150D6Packet0515_pairs05, w150D6Packet0515_pairs06, w150D6Packet0515_pairs07, w150D6Packet0515_pairs08, w150D6Packet0515_pairs09, w150D6Packet0515_pairs10] <;> decide

theorem w150D6Packet0515_volumes01 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes02 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes03 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes04 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes05 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes06 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes07 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes08 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes09 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes10 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes11 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes12 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes13 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes14 : sliceAll (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0515_volumes_all : sliceLedger (List.finRange w150D6Packet0515Packet.masses.length) (w150D6Packet0515Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0515_volumes01, w150D6Packet0515_volumes02, w150D6Packet0515_volumes03, w150D6Packet0515_volumes04, w150D6Packet0515_volumes05, w150D6Packet0515_volumes06, w150D6Packet0515_volumes07, w150D6Packet0515_volumes08, w150D6Packet0515_volumes09, w150D6Packet0515_volumes10, w150D6Packet0515_volumes11, w150D6Packet0515_volumes12, w150D6Packet0515_volumes13, w150D6Packet0515_volumes14] <;> decide

def w150D6Packet0515 : List (ChamberPacket 5) := [w150D6Packet0515Packet]

theorem w150D6Packet0515_checked : w150D6Packet0515.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0515_misc w150D6Packet0515_vertices_all_standard w150D6Packet0515_planes_all w150D6Packet0515_pairs_all w150D6Packet0515_volumes_all, rfl⟩

theorem w150D6Packet0515_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0515) 32651735040000000000000 177177600 = true := by decide +kernel


end Goldbach.DS7.Finite
