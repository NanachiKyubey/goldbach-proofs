import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part134
import Goldbach.DoubleSieve7Data150MassD6Part135
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0475Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9804, 9984, 13728, 13918, 14002, 14164], 21⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 3, 4, 8, 5], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 10, 6, 5], ![0, 1, 3, 10, 8, 5], ![0, 1, 11, 2, 6, 5], ![0, 1, 11, 10, 6, 5], ![0, 1, 11, 10, 8, 5], ![0, 12, 13, 3, 4, 9], ![0, 12, 1, 3, 7, 4], ![0, 12, 1, 3, 4, 9], ![0, 12, 14, 13, 4, 9], ![0, 12, 14, 1, 7, 4], ![0, 12, 14, 1, 4, 9], ![0, 14, 1, 2, 4, 5], ![0, 14, 1, 2, 7, 4], ![0, 14, 1, 4, 8, 5], ![0, 14, 1, 4, 9, 8], ![0, 14, 1, 11, 2, 5], ![0, 14, 1, 11, 8, 5], ![0, 14, 15, 16, 4, 5], ![0, 14, 15, 2, 4, 5], ![0, 14, 15, 2, 7, 4], ![0, 14, 13, 16, 4, 5], ![0, 14, 13, 4, 8, 5], ![0, 14, 13, 4, 9, 8], ![0, 14, 13, 17, 16, 5], ![0, 14, 13, 17, 8, 5], ![0, 14, 18, 15, 16, 5], ![0, 14, 18, 15, 2, 5], ![0, 14, 18, 17, 16, 5], ![0, 14, 18, 17, 8, 5], ![0, 14, 18, 11, 2, 5], ![0, 14, 18, 11, 8, 5], ![0, 12, 19, 20, 15, 2], ![0, 12, 19, 18, 11, 2], ![0, 12, 19, 18, 15, 2], ![0, 12, 20, 15, 2, 7], ![0, 12, 14, 1, 2, 7], ![0, 12, 14, 1, 11, 2], ![0, 12, 14, 15, 2, 7], ![0, 12, 14, 18, 11, 2], ![0, 12, 14, 18, 15, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3384⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4044, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [0, 1, 2, 16, 17, 22, 23, 24], [3, 4, 5, 6, 18, 19, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [0, 1, 2, 16, 17, 22, 23, 24, 25], [7, 8, 9, 20, 21, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨1596, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1596⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 18, 19, 25, 26, 27, 28, 29], [7, 8, 9, 20, 21, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 1980⟩⟩, [5, 8], [6, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [7, 20, 30, 31, 34], [8, 9, 21, 32, 33, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 8⟩, ⟨0, 6⟩], ⟨0, 17772⟩⟩, [10], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 9444⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 9456⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨7656, 0⟩⟩, [14, 18], [15, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩], ⟨24252, 0⟩⟩, [16, 23], [17, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4044⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 9408⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 10⟩, ⟨0, 12⟩], ⟨0, 32376⟩⟩, [16, 17, 18, 19, 20, 21, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4080⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨13452, 0⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨4044, 0⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨32376, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 5400⟩⟩, [28, 30, 31, 32], [29, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 9⟩], ⟨0, 14880⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 6⟩], ⟨0, 13560⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7380⟩⟩, [36], [37, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10116, 0⟩⟩, [36, 37, 38], [39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨12852, 0⟩⟩, [36, 37, 38], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [37, 43], [38, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2736, 0⟩⟩, [39], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 11⟩], ⟨0, 22968⟩⟩, [40, 42], [41, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [40, 41], [42]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩], ⟨0, 13512⟩⟩, [40, 41], [43, 44]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [18, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 2, 2, 3, 3, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [2, 2, 3, 3, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [18, 9, 9, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [9, 9, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [11, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 24, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23], [19, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23], [25, 25, 3, 3, 9, 9, 9, 9, 9, 9, 23, 23, 23, 23, 23, 23, 23, 23, 23], [26, 22, 22, 9, 9, 9, 9, 9, 9, 23, 23, 23, 23, 23, 23, 23, 23, 23], [22, 22, 9, 9, 9, 9, 9, 9, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 9, 9, 9, 9, 9, 9, 23, 23, 23, 23, 23, 23, 23, 23, 23], [9, 9, 9, 9, 9, 9, 23, 23, 23, 23, 23, 23, 23, 23, 23], [28, 11, 11, 27, 27, 23, 23, 23, 23, 23, 23, 23, 23, 23], [11, 11, 27, 27, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23], [29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23], [11, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23], [30, 30, 31, 32, 32, 32, 32, 32], [33, 31, 32, 32, 32, 32, 32], [31, 32, 32, 32, 32, 32], [34, 34, 34, 34, 34], [35, 36, 37, 37], [36, 37, 37], [35, 35], [33], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨24, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827010528188246276138300881086773041323678817776041984⟩

theorem w150D6Packet0475_misc : w150D6Packet0475Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0475_vertices01 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices02 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices03 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices04 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices05 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices06 : sliceAll w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 20 1 = true := by
  decide +kernel

theorem w150D6Packet0475_vertices_all : sliceLedger w150D6Packet0475Packet.geometry.vertices (fastVertexTest w150D6Packet0475Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0475_vertices01, w150D6Packet0475_vertices02, w150D6Packet0475_vertices03, w150D6Packet0475_vertices04, w150D6Packet0475_vertices05, w150D6Packet0475_vertices06] <;> decide

theorem w150D6Packet0475_vertices_all_standard : sliceLedger w150D6Packet0475Packet.geometry.vertices (w150D6Packet0475Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0475_vertices_all

theorem w150D6Packet0475_planes01 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes02 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes03 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes04 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes05 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes06 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes07 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes08 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes09 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes10 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes11 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes12 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0475_planes13 : sliceAll w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 36 2 = true := by
  decide +kernel

theorem w150D6Packet0475_planes_all : sliceLedger w150D6Packet0475Packet.geometry.planes (fun G => G.check w150D6Packet0475Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0475_planes01, w150D6Packet0475_planes02, w150D6Packet0475_planes03, w150D6Packet0475_planes04, w150D6Packet0475_planes05, w150D6Packet0475_planes06, w150D6Packet0475_planes07, w150D6Packet0475_planes08, w150D6Packet0475_planes09, w150D6Packet0475_planes10, w150D6Packet0475_planes11, w150D6Packet0475_planes12, w150D6Packet0475_planes13] <;> decide

theorem w150D6Packet0475_pairs01 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs02 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs03 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs04 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs05 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs06 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs07 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs08 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs09 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs10 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs11 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs12 : sliceAll (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0475_pairs_all : sliceLedger (List.range w150D6Packet0475Packet.geometry.faces.length) w150D6Packet0475Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0475_pairs01, w150D6Packet0475_pairs02, w150D6Packet0475_pairs03, w150D6Packet0475_pairs04, w150D6Packet0475_pairs05, w150D6Packet0475_pairs06, w150D6Packet0475_pairs07, w150D6Packet0475_pairs08, w150D6Packet0475_pairs09, w150D6Packet0475_pairs10, w150D6Packet0475_pairs11, w150D6Packet0475_pairs12] <;> decide

theorem w150D6Packet0475_volumes01 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes02 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes03 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes04 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes05 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes06 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes07 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes08 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes09 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes10 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes11 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes12 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes13 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes14 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes15 : sliceAll (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0475_volumes_all : sliceLedger (List.finRange w150D6Packet0475Packet.masses.length) (w150D6Packet0475Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0475_volumes01, w150D6Packet0475_volumes02, w150D6Packet0475_volumes03, w150D6Packet0475_volumes04, w150D6Packet0475_volumes05, w150D6Packet0475_volumes06, w150D6Packet0475_volumes07, w150D6Packet0475_volumes08, w150D6Packet0475_volumes09, w150D6Packet0475_volumes10, w150D6Packet0475_volumes11, w150D6Packet0475_volumes12, w150D6Packet0475_volumes13, w150D6Packet0475_volumes14, w150D6Packet0475_volumes15] <;> decide

def w150D6Packet0475 : List (ChamberPacket 5) := [w150D6Packet0475Packet]

theorem w150D6Packet0475_checked : w150D6Packet0475.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0475_misc w150D6Packet0475_vertices_all_standard w150D6Packet0475_planes_all w150D6Packet0475_pairs_all w150D6Packet0475_volumes_all, rfl⟩

theorem w150D6Packet0475_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0475) 32651735040000000000000 774835200 = true := by decide +kernel


end Goldbach.DS7.Finite
