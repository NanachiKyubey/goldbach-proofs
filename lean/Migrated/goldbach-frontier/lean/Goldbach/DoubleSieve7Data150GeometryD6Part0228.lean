import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0228Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11670, 11834, 11902, 12066, 13968, 14160], 21⟩, [⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 6, 3, 5], ![0, 1, 11, 6, 5, 7], ![0, 1, 11, 5, 10, 7], ![0, 1, 11, 5, 12, 10], ![0, 1, 11, 9, 6, 7], ![0, 1, 11, 9, 10, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 5, 7], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 16, 8, 2, 6, 7], ![0, 16, 8, 9, 6, 7], ![0, 16, 8, 9, 10, 7], ![0, 16, 13, 2, 6, 7], ![0, 16, 13, 14, 6, 7], ![0, 16, 13, 14, 15, 7], ![0, 16, 17, 9, 6, 7], ![0, 16, 17, 9, 10, 7], ![0, 16, 17, 14, 6, 7], ![0, 16, 17, 14, 15, 7], ![0, 16, 17, 18, 10, 7], ![0, 16, 17, 18, 15, 7], ![0, 19, 11, 6, 3, 5], ![0, 19, 11, 6, 5, 7], ![0, 19, 11, 5, 10, 7], ![0, 19, 11, 5, 12, 10], ![0, 19, 11, 9, 6, 7], ![0, 19, 11, 9, 10, 7], ![0, 19, 14, 6, 3, 5], ![0, 19, 14, 6, 5, 7], ![0, 19, 14, 15, 5, 7], ![0, 19, 20, 5, 10, 7], ![0, 19, 20, 5, 12, 10], ![0, 19, 20, 15, 5, 7], ![0, 19, 20, 18, 10, 7], ![0, 19, 20, 18, 15, 7], ![0, 19, 17, 9, 6, 7], ![0, 19, 17, 9, 10, 7], ![0, 19, 17, 14, 6, 7], ![0, 19, 17, 14, 15, 7], ![0, 19, 17, 18, 10, 7], ![0, 19, 17, 18, 15, 7]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [0, 1, 2, 6, 7, 12, 13, 14, 15, 16, 17, 30, 31, 36, 37, 38, 41], [3, 4, 5, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [12, 13, 14, 15, 16, 17, 36, 37, 38, 41]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 10572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [1, 6, 13, 15, 30, 36], [2, 7, 14, 16, 31, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [3, 18, 21, 22, 23], [4, 5, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [4, 10, 19, 24, 26, 27, 34, 44, 46, 47], [5, 11, 20, 25, 28, 29, 35, 45, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [6, 7, 30, 31, 36, 37, 38], [8, 9, 32, 33, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6996, 0⟩⟩, [8, 32], [9, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [8, 9, 32, 33, 39, 40, 41, 42, 43], [10, 11, 34, 35, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [15, 16, 36, 37], [17, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [18, 19, 20, 24, 25, 28, 42, 44, 45, 48], [21, 22, 23, 26, 27, 29, 43, 46, 47, 49]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [22, 26, 46], [23, 27, 47]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [24, 25, 44, 45], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [30, 31, 32, 33, 34, 35], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9912, 0⟩⟩, [39], [40]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 10, 10, 1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [7, 7, 15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 17, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 15, 15, 19, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 19, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 10, 10, 1, 1, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [10, 10, 1, 1, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [11, 12, 12, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [9, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [6, 14, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [14, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [21, 3, 4, 4, 12, 12, 12, 12, 12, 12], [3, 4, 4, 12, 12, 12, 12, 12, 12], [1, 1, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [9, 15, 15, 19, 19], [15, 15, 19, 19], [18, 9, 9], [9, 9], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨48, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430586734059832381152374744202812898679216668672⟩

theorem w150D6Packet0228_misc : w150D6Packet0228Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0228_vertices01 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices02 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices03 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices04 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices05 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices06 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 20 1 = true := by
  decide +kernel

theorem w150D6Packet0228_vertices_all : sliceLedger w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_vertices01, w150D6Packet0228_vertices02, w150D6Packet0228_vertices03, w150D6Packet0228_vertices04, w150D6Packet0228_vertices05, w150D6Packet0228_vertices06] <;> decide

theorem w150D6Packet0228_vertices_all_standard : sliceLedger w150D6Packet0228Packet.geometry.vertices (w150D6Packet0228Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0228_vertices_all

theorem w150D6Packet0228_planes01 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes02 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes03 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes04 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes05 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes06 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes07 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0228_planes08 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 21 1 = true := by
  decide +kernel

theorem w150D6Packet0228_planes_all : sliceLedger w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_planes01, w150D6Packet0228_planes02, w150D6Packet0228_planes03, w150D6Packet0228_planes04, w150D6Packet0228_planes05, w150D6Packet0228_planes06, w150D6Packet0228_planes07, w150D6Packet0228_planes08] <;> decide

theorem w150D6Packet0228_pairs01 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs02 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs03 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs04 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs05 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs06 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs07 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs08 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs09 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs10 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs11 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs12 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs13 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0228_pairs_all : sliceLedger (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_pairs01, w150D6Packet0228_pairs02, w150D6Packet0228_pairs03, w150D6Packet0228_pairs04, w150D6Packet0228_pairs05, w150D6Packet0228_pairs06, w150D6Packet0228_pairs07, w150D6Packet0228_pairs08, w150D6Packet0228_pairs09, w150D6Packet0228_pairs10, w150D6Packet0228_pairs11, w150D6Packet0228_pairs12, w150D6Packet0228_pairs13] <;> decide

theorem w150D6Packet0228_volumes01 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes02 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes03 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes04 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes05 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes06 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes07 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes08 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes09 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes10 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes11 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes12 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes13 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes14 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes15 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes16 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes17 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0228_volumes_all : sliceLedger (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_volumes01, w150D6Packet0228_volumes02, w150D6Packet0228_volumes03, w150D6Packet0228_volumes04, w150D6Packet0228_volumes05, w150D6Packet0228_volumes06, w150D6Packet0228_volumes07, w150D6Packet0228_volumes08, w150D6Packet0228_volumes09, w150D6Packet0228_volumes10, w150D6Packet0228_volumes11, w150D6Packet0228_volumes12, w150D6Packet0228_volumes13, w150D6Packet0228_volumes14, w150D6Packet0228_volumes15, w150D6Packet0228_volumes16, w150D6Packet0228_volumes17] <;> decide

def w150D6Packet0228 : List (ChamberPacket 5) := [w150D6Packet0228Packet]

theorem w150D6Packet0228_checked : w150D6Packet0228.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0228_misc w150D6Packet0228_vertices_all_standard w150D6Packet0228_planes_all w150D6Packet0228_pairs_all w150D6Packet0228_volumes_all, rfl⟩

theorem w150D6Packet0228_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0228) 32651735040000000000000 508032000 = true := by decide +kernel


end Goldbach.DS7.Finite
