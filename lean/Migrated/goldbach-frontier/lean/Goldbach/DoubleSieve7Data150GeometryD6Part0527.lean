import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part154
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0527Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9192, 10206, 12154, 13328, 13540, 13580], 20⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 3, 8, 6], ![0, 1, 2, 3, 9, 8], ![0, 1, 10, 2, 7, 8], ![0, 1, 10, 2, 9, 8], ![0, 11, 1, 7, 6, 4], ![0, 11, 1, 7, 8, 6], ![0, 11, 1, 10, 7, 8], ![0, 11, 12, 1, 6, 4], ![0, 13, 1, 10, 2, 7], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 4], ![0, 13, 11, 1, 10, 7], ![0, 13, 11, 1, 7, 4], ![0, 13, 11, 12, 1, 4], ![0, 13, 14, 2, 4, 5], ![0, 13, 14, 2, 7, 4], ![0, 13, 14, 11, 7, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 12, 4, 5], ![0, 13, 14, 12, 15, 16], ![0, 13, 14, 12, 16, 5], ![0, 13, 14, 11, 12, 15], ![0, 13, 14, 11, 17, 15], ![0, 13, 12, 1, 4, 5], ![0, 13, 12, 18, 1, 5], ![0, 13, 12, 18, 16, 5], ![0, 13, 12, 18, 15, 16], ![0, 19, 10, 2, 7, 8], ![0, 19, 10, 2, 9, 8], ![0, 19, 11, 10, 7, 8], ![0, 19, 13, 10, 2, 7], ![0, 19, 13, 11, 10, 7], ![0, 19, 13, 14, 2, 7], ![0, 19, 13, 14, 11, 7], ![0, 19, 13, 14, 11, 17]], [
      ⟨⟨![⟨102, 0⟩, ⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨206856, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨102, 0⟩, ⟨153, 0⟩], ⟨241740, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨183600, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨100, 0⟩, ⟨151, 0⟩], ⟨218940, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 31, 32], [8, 9, 10, 11, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 31, 32], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 37, 38]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨25, 0⟩, ⟨25, 0⟩], ⟨46116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [31, 32, 33, 34, 35, 36, 37, 38]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩], ⟨188160, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1140⟩⟩, [2, 3, 6, 31], [4, 5, 7, 32]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨163080, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨135, 0⟩, ⟨147, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩], ⟨303780, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨100, 0⟩, ⟨153, 0⟩], ⟨182820, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩, ⟨86, 0⟩, ⟨129, 0⟩], ⟨203820, 0⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [8, 9, 10, 11, 33], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36, 37, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩], ⟨19848, 0⟩⟩, [8, 9, 10, 11], [31, 32, 33, 34, 35, 36, 37, 38]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 117⟩, ⟨0, 121⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 138912⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 34], [15, 16, 17, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [12, 13, 14, 34], [18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨23256, 0⟩⟩, [12, 13, 14], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨29016, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32, 33, 34, 35, 36, 37, 38]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨117, 0⟩, ⟨121, 0⟩, ⟨0, 17⟩, ⟨34, 0⟩], ⟨160344, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 251⟩, ⟨0, 259⟩, ⟨17, 0⟩, ⟨0, 102⟩], ⟨0, 346776⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨0, 157⟩, ⟨0, 165⟩, ⟨111, 0⟩, ⟨86, 0⟩], ⟨0, 8376⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 6744⟩⟩, [15, 16, 17, 35], [18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 45696⟩⟩, [15, 16, 17, 20, 21], [22, 23, 24, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨100, 0⟩, ⟨104, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨137496, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [18, 19, 36], [20, 21, 37]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨408, 0⟩⟩, [18, 19], [22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [18, 19, 36], [25, 26, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨68952, 0⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨0, 300⟩, ⟨0, 312⟩, ⟨188, 0⟩, ⟨0, 0⟩], ⟨0, 157560⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [20, 21, 28, 29, 37], [25, 26, 30, 38]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨85, 0⟩, ⟨0, 0⟩], ⟨23256, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 100⟩, ⟨0, 104⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨0, 22440⟩⟩, [22], [24]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [22, 23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨150, 0⟩, ⟨156, 0⟩, ⟨196, 0⟩, ⟨0, 0⟩], ⟨372840, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨15504, 0⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 99⟩, ⟨0, 105⟩, ⟨170, 0⟩, ⟨102, 0⟩], ⟨115464, 0⟩⟩, [27], [30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩], ⟨0, 3144⟩⟩, [28], [29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [11, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19], [20, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19], [22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19], [23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19], [25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [30, 24, 24, 24, 31, 31, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 24, 31, 31, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [32, 33, 34, 34, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [35, 34, 34, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [34, 34, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [36, 29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [29, 29, 29, 29, 19, 19, 19, 19, 19, 19, 19, 19], [37, 37, 38, 19, 19, 19, 19, 19, 19, 19, 19], [39, 31, 19, 19, 19, 19, 19, 19, 19, 19], [31, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19], [8, 4, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5], [13, 13, 13, 13, 13], [16, 17, 17, 17], [23, 23, 23], [26, 28], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0919 w150MassD6Chunk0919_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0920 w150MassD6Chunk0920_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0921 w150MassD6Chunk0921_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0922 w150MassD6Chunk0922_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨2, by decide⟩],
    161390602950985728260058146049066237407203956890372466462393073955475498444362221704446798361412678702595572315728117760⟩

theorem w150D6Packet0527_misc : w150D6Packet0527Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0527_vertices01 : sliceAll w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0527_vertices02 : sliceAll w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0527_vertices03 : sliceAll w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0527_vertices04 : sliceAll w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0527_vertices05 : sliceAll w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0527_vertices_all : sliceLedger w150D6Packet0527Packet.geometry.vertices (fastVertexTest w150D6Packet0527Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0527_vertices01, w150D6Packet0527_vertices02, w150D6Packet0527_vertices03, w150D6Packet0527_vertices04, w150D6Packet0527_vertices05] <;> decide

theorem w150D6Packet0527_vertices_all_standard : sliceLedger w150D6Packet0527Packet.geometry.vertices (w150D6Packet0527Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0527_vertices_all

theorem w150D6Packet0527_planes01 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes02 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes03 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes04 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes05 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes06 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes07 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes08 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes09 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes10 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes11 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes12 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes13 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0527_planes14 : sliceAll w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0527_planes_all : sliceLedger w150D6Packet0527Packet.geometry.planes (fun G => G.check w150D6Packet0527Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0527_planes01, w150D6Packet0527_planes02, w150D6Packet0527_planes03, w150D6Packet0527_planes04, w150D6Packet0527_planes05, w150D6Packet0527_planes06, w150D6Packet0527_planes07, w150D6Packet0527_planes08, w150D6Packet0527_planes09, w150D6Packet0527_planes10, w150D6Packet0527_planes11, w150D6Packet0527_planes12, w150D6Packet0527_planes13, w150D6Packet0527_planes14] <;> decide

theorem w150D6Packet0527_pairs01 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs02 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs03 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs04 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs05 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs06 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs07 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs08 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs09 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs10 : sliceAll (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 36 3 = true := by
  decide +kernel

theorem w150D6Packet0527_pairs_all : sliceLedger (List.range w150D6Packet0527Packet.geometry.faces.length) w150D6Packet0527Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0527_pairs01, w150D6Packet0527_pairs02, w150D6Packet0527_pairs03, w150D6Packet0527_pairs04, w150D6Packet0527_pairs05, w150D6Packet0527_pairs06, w150D6Packet0527_pairs07, w150D6Packet0527_pairs08, w150D6Packet0527_pairs09, w150D6Packet0527_pairs10] <;> decide

theorem w150D6Packet0527_volumes01 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes02 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes03 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes04 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes05 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes06 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes07 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes08 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes09 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes10 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes11 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes12 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes13 : sliceAll (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0527_volumes_all : sliceLedger (List.finRange w150D6Packet0527Packet.masses.length) (w150D6Packet0527Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0527_volumes01, w150D6Packet0527_volumes02, w150D6Packet0527_volumes03, w150D6Packet0527_volumes04, w150D6Packet0527_volumes05, w150D6Packet0527_volumes06, w150D6Packet0527_volumes07, w150D6Packet0527_volumes08, w150D6Packet0527_volumes09, w150D6Packet0527_volumes10, w150D6Packet0527_volumes11, w150D6Packet0527_volumes12, w150D6Packet0527_volumes13] <;> decide

def w150D6Packet0527 : List (ChamberPacket 5) := [w150D6Packet0527Packet]

theorem w150D6Packet0527_checked : w150D6Packet0527.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0527_misc w150D6Packet0527_vertices_all_standard w150D6Packet0527_planes_all w150D6Packet0527_pairs_all w150D6Packet0527_volumes_all, rfl⟩

theorem w150D6Packet0527_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0527) 32651735040000000000000 3532032000 = true := by decide +kernel


end Goldbach.DS7.Finite
