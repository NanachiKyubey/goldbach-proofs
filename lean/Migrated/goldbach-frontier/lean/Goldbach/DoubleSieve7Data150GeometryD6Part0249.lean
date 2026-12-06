import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part063
import Goldbach.DoubleSieve7Data150MassD6Part064
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0249Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9918, 11172, 11262, 11334, 13320, 14994], 20⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 6, 4, 8], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 10, 4, 5], ![0, 1, 9, 10, 11, 5], ![0, 1, 12, 6, 3, 4], ![0, 1, 12, 6, 7, 8], ![0, 1, 12, 6, 4, 8], ![0, 1, 12, 9, 3, 4], ![0, 1, 12, 9, 10, 4], ![0, 1, 12, 13, 7, 8], ![0, 1, 12, 13, 14, 8], ![0, 1, 12, 10, 4, 8], ![0, 1, 12, 10, 14, 8], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 8], ![0, 15, 2, 6, 4, 8], ![0, 15, 16, 3, 4, 5], ![0, 15, 16, 2, 4, 5], ![0, 15, 16, 2, 4, 8], ![0, 15, 16, 17, 2, 8], ![0, 18, 9, 3, 4, 5], ![0, 18, 9, 10, 4, 5], ![0, 18, 9, 10, 11, 5], ![0, 18, 16, 3, 4, 5], ![0, 18, 1, 2, 4, 5], ![0, 18, 1, 2, 4, 8], ![0, 18, 1, 10, 4, 5], ![0, 18, 1, 10, 11, 5], ![0, 18, 1, 10, 4, 8], ![0, 18, 1, 10, 14, 8], ![0, 18, 19, 1, 2, 8], ![0, 18, 19, 1, 14, 8], ![0, 18, 19, 17, 2, 8], ![0, 18, 16, 2, 4, 5], ![0, 18, 16, 2, 4, 8], ![0, 18, 16, 17, 2, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨32, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨37272, 0⟩⟩, [0, 16], [1, 2, 3, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 80136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [1, 7, 17], [2, 8, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 7, 17], [3, 9, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2, 8, 12, 13, 18], [3, 9, 14, 15, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 60⟩], ⟨0, 88716⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨30, 0⟩, ⟨47, 0⟩], ⟨80136, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 44358⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4824⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1572⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 8, 9, 10, 28, 29, 34], [11, 14, 15, 32, 33, 35]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9396, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 10404⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 32⟩], ⟨0, 74544⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 47⟩], ⟨0, 24888⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 49⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 81996⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩, ⟨47, 0⟩], ⟨0, 30360⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 81⟩, ⟨13, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨21, 0⟩, ⟨47, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨44220, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [28, 29, 30, 31, 32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨44220, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 60⟩], ⟨0, 100980⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨60, 0⟩], ⟨100980, 0⟩⟩, [34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨13, 0⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨13, 0⟩, ⟨0, 47⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [37, 38], [39]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 13, 13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [17, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [18, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [6, 7, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [8, 19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 5, 5, 5, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 22, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 30, 30, 14, 14, 31, 31, 31, 32, 32, 32], [30, 30, 14, 14, 31, 31, 31, 32, 32, 32], [33, 34, 34, 31, 31, 31, 32, 32, 32], [34, 34, 31, 31, 31, 32, 32, 32], [35, 31, 31, 31, 32, 32, 32], [31, 31, 31, 32, 32, 32], [14, 32, 36, 36, 36], [32, 36, 36, 36], [36, 36, 36], [37, 38], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0377 w150MassD6Chunk0377_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0378 w150MassD6Chunk0378_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0379 w150MassD6Chunk0379_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237326127530085374258808415685761358973013852160⟩

theorem w150D6Packet0249_misc : w150D6Packet0249Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0249_vertices01 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0249_vertices02 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0249_vertices03 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0249_vertices04 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0249_vertices05 : sliceAll w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0249_vertices_all : sliceLedger w150D6Packet0249Packet.geometry.vertices (fastVertexTest w150D6Packet0249Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_vertices01, w150D6Packet0249_vertices02, w150D6Packet0249_vertices03, w150D6Packet0249_vertices04, w150D6Packet0249_vertices05] <;> decide

theorem w150D6Packet0249_vertices_all_standard : sliceLedger w150D6Packet0249Packet.geometry.vertices (w150D6Packet0249Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0249_vertices_all

theorem w150D6Packet0249_planes01 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes02 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes03 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes04 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes05 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes06 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes07 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes08 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes09 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes10 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes11 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes12 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes13 : sliceAll w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0249_planes_all : sliceLedger w150D6Packet0249Packet.geometry.planes (fun G => G.check w150D6Packet0249Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_planes01, w150D6Packet0249_planes02, w150D6Packet0249_planes03, w150D6Packet0249_planes04, w150D6Packet0249_planes05, w150D6Packet0249_planes06, w150D6Packet0249_planes07, w150D6Packet0249_planes08, w150D6Packet0249_planes09, w150D6Packet0249_planes10, w150D6Packet0249_planes11, w150D6Packet0249_planes12, w150D6Packet0249_planes13] <;> decide

theorem w150D6Packet0249_pairs01 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs02 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs03 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs04 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs05 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs06 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs07 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs08 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs09 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs10 : sliceAll (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0249_pairs_all : sliceLedger (List.range w150D6Packet0249Packet.geometry.faces.length) w150D6Packet0249Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_pairs01, w150D6Packet0249_pairs02, w150D6Packet0249_pairs03, w150D6Packet0249_pairs04, w150D6Packet0249_pairs05, w150D6Packet0249_pairs06, w150D6Packet0249_pairs07, w150D6Packet0249_pairs08, w150D6Packet0249_pairs09, w150D6Packet0249_pairs10] <;> decide

theorem w150D6Packet0249_volumes01 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes02 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes03 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes04 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes05 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes06 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes07 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes08 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes09 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes10 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes11 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes12 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes13 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes14 : sliceAll (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0249_volumes_all : sliceLedger (List.finRange w150D6Packet0249Packet.masses.length) (w150D6Packet0249Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0249_volumes01, w150D6Packet0249_volumes02, w150D6Packet0249_volumes03, w150D6Packet0249_volumes04, w150D6Packet0249_volumes05, w150D6Packet0249_volumes06, w150D6Packet0249_volumes07, w150D6Packet0249_volumes08, w150D6Packet0249_volumes09, w150D6Packet0249_volumes10, w150D6Packet0249_volumes11, w150D6Packet0249_volumes12, w150D6Packet0249_volumes13, w150D6Packet0249_volumes14] <;> decide

def w150D6Packet0249 : List (ChamberPacket 5) := [w150D6Packet0249Packet]

theorem w150D6Packet0249_checked : w150D6Packet0249.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0249_misc w150D6Packet0249_vertices_all_standard w150D6Packet0249_planes_all w150D6Packet0249_pairs_all w150D6Packet0249_volumes_all, rfl⟩

theorem w150D6Packet0249_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0249) 32651735040000000000000 30340396800 = true := by decide +kernel


end Goldbach.DS7.Finite
