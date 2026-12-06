import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part050
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0220Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10440, 11304, 12432, 13296, 13968, 14160], 21⟩, [⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 10, 11, 8, 5], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 7, 4, 5], ![0, 1, 12, 9, 6, 4], ![0, 1, 12, 9, 7, 4], ![0, 1, 12, 10, 7, 4], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 8, 5], ![0, 13, 1, 11, 8, 5], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 8, 5], ![0, 13, 14, 15, 3, 5], ![0, 16, 10, 11, 8, 5], ![0, 16, 10, 7, 8, 5], ![0, 16, 10, 7, 4, 5], ![0, 16, 13, 11, 8, 5], ![0, 16, 13, 14, 8, 5], ![0, 16, 13, 14, 15, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 14, 8, 5], ![0, 16, 17, 14, 15, 5], ![0, 16, 17, 18, 4, 5], ![0, 16, 17, 18, 15, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 8, 5], ![0, 19, 2, 7, 4, 5], ![0, 19, 2, 9, 6, 4], ![0, 19, 2, 9, 7, 4], ![0, 19, 14, 2, 3, 5], ![0, 19, 14, 2, 8, 5], ![0, 19, 14, 15, 3, 5], ![0, 19, 17, 7, 8, 5], ![0, 19, 17, 7, 4, 5], ![0, 19, 17, 14, 8, 5], ![0, 19, 17, 14, 15, 5], ![0, 19, 17, 18, 4, 5], ![0, 19, 17, 18, 15, 5], ![0, 19, 20, 3, 4, 5], ![0, 19, 20, 3, 6, 4], ![0, 19, 20, 15, 3, 5], ![0, 19, 20, 18, 4, 5], ![0, 19, 20, 18, 15, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9912, 0⟩⟩, [0, 2, 3, 6, 7, 8, 30, 32, 33, 45], [1, 4, 5, 9, 10, 11, 31, 34, 35, 46]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 127728⟩⟩, [0, 1, 30, 31], [2, 3, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨11040, 0⟩⟩, [0, 1, 30, 31], [4, 5, 34, 35]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 63864⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨5520, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 45, 46], [12, 13, 14, 15, 16, 17, 36, 37, 38, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 10572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 45, 46], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39, 40, 41, 42, 43, 44, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 10140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨88, 0⟩, ⟨85, 0⟩, ⟨66, 0⟩, ⟨66, 0⟩], ⟨214716, 0⟩⟩, [2, 7, 32], [3, 8, 33]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [4, 9, 34], [5, 10, 35]⟩,
      ⟨⟨![⟨126, 0⟩, ⟨173, 0⟩, ⟨173, 0⟩, ⟨132, 0⟩, ⟨132, 0⟩], ⟨429432, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 38484⟩⟩, [12, 15, 36], [13, 16, 37]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 76968⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 55248⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [12, 13, 14, 15, 16, 17, 36, 37, 38, 47], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39, 40, 41, 42, 43, 44, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 3372⟩⟩, [12, 13, 14, 15, 16, 17], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 27624⟩⟩, [15, 16, 36, 37], [17, 38]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 35736⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [18, 19, 20, 24, 25, 28, 39, 40, 43, 48], [21, 22, 23, 26, 27, 29, 41, 42, 44, 49]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨41, 0⟩, ⟨0, 4⟩], ⟨35172, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨53292, 0⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 17868⟩⟩, [19, 24, 39], [20, 25, 40]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨44, 0⟩, ⟨44, 0⟩], ⟨76968, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 40⟩], ⟨0, 29676⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨38484, 0⟩⟩, [22, 26, 41], [23, 27, 42]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨41, 0⟩, ⟨0, 4⟩], ⟨35172, 0⟩⟩, [24, 25, 39, 40], [28, 29, 43, 44]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨3, 0⟩, ⟨0, 40⟩], ⟨0, 29676⟩⟩, [26, 27, 41, 42], [28, 29, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 20280⟩⟩, [30, 31, 32, 33, 34, 35], [45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 6744⟩⟩, [36, 37, 38], [45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨38, 0⟩, ⟨36, 0⟩], ⟨106584, 0⟩⟩, [39, 40, 41, 42, 43, 44], [45, 46, 47, 48, 49]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [12, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 23, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 24, 24, 24, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 19, 19, 26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 19, 26, 26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 27, 27, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [27, 27, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [0, 1, 1, 2, 2, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [1, 1, 2, 2, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [8, 0, 0, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [0, 0, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [9, 5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [5, 5, 5, 6, 6, 6, 6, 6, 6, 28, 28, 28, 28, 28], [12, 17, 15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [17, 15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [15, 15, 15, 15, 15, 15, 29, 29, 29, 29, 29], [22, 19, 19, 26, 26, 30, 30, 30, 30, 30], [19, 19, 26, 26, 30, 30, 30, 30, 30], [25, 27, 27, 30, 30, 30, 30, 30], [27, 27, 30, 30, 30, 30, 30], [19, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30], [0, 5, 6, 6], [5, 6, 6], [15, 15], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0295 w150MassD6Chunk0295_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0296 w150MassD6Chunk0296_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0297 w150MassD6Chunk0297_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0298 w150MassD6Chunk0298_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0299 w150MassD6Chunk0299_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784718215243084558889331830472348655298638875151283041974878208⟩

theorem w150D6Packet0220_misc : w150D6Packet0220Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0220_vertices01 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices02 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices03 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices04 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices05 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices06 : sliceAll w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 20 1 = true := by
  decide +kernel

theorem w150D6Packet0220_vertices_all : sliceLedger w150D6Packet0220Packet.geometry.vertices (fastVertexTest w150D6Packet0220Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_vertices01, w150D6Packet0220_vertices02, w150D6Packet0220_vertices03, w150D6Packet0220_vertices04, w150D6Packet0220_vertices05, w150D6Packet0220_vertices06] <;> decide

theorem w150D6Packet0220_vertices_all_standard : sliceLedger w150D6Packet0220Packet.geometry.vertices (w150D6Packet0220Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0220_vertices_all

theorem w150D6Packet0220_planes01 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes02 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes03 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes04 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes05 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes06 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes07 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes08 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes09 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes10 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0220_planes11 : sliceAll w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0220_planes_all : sliceLedger w150D6Packet0220Packet.geometry.planes (fun G => G.check w150D6Packet0220Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_planes01, w150D6Packet0220_planes02, w150D6Packet0220_planes03, w150D6Packet0220_planes04, w150D6Packet0220_planes05, w150D6Packet0220_planes06, w150D6Packet0220_planes07, w150D6Packet0220_planes08, w150D6Packet0220_planes09, w150D6Packet0220_planes10, w150D6Packet0220_planes11] <;> decide

theorem w150D6Packet0220_pairs01 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs02 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs03 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs04 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs05 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs06 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs07 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs08 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs09 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs10 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs11 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs12 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs13 : sliceAll (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0220_pairs_all : sliceLedger (List.range w150D6Packet0220Packet.geometry.faces.length) w150D6Packet0220Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_pairs01, w150D6Packet0220_pairs02, w150D6Packet0220_pairs03, w150D6Packet0220_pairs04, w150D6Packet0220_pairs05, w150D6Packet0220_pairs06, w150D6Packet0220_pairs07, w150D6Packet0220_pairs08, w150D6Packet0220_pairs09, w150D6Packet0220_pairs10, w150D6Packet0220_pairs11, w150D6Packet0220_pairs12, w150D6Packet0220_pairs13] <;> decide

theorem w150D6Packet0220_volumes01 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes02 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes03 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes04 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes05 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes06 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes07 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes08 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes09 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes10 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes11 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes12 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes13 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes14 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes15 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes16 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes17 : sliceAll (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0220_volumes_all : sliceLedger (List.finRange w150D6Packet0220Packet.masses.length) (w150D6Packet0220Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0220_volumes01, w150D6Packet0220_volumes02, w150D6Packet0220_volumes03, w150D6Packet0220_volumes04, w150D6Packet0220_volumes05, w150D6Packet0220_volumes06, w150D6Packet0220_volumes07, w150D6Packet0220_volumes08, w150D6Packet0220_volumes09, w150D6Packet0220_volumes10, w150D6Packet0220_volumes11, w150D6Packet0220_volumes12, w150D6Packet0220_volumes13, w150D6Packet0220_volumes14, w150D6Packet0220_volumes15, w150D6Packet0220_volumes16, w150D6Packet0220_volumes17] <;> decide

def w150D6Packet0220 : List (ChamberPacket 5) := [w150D6Packet0220Packet]

theorem w150D6Packet0220_checked : w150D6Packet0220.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0220_misc w150D6Packet0220_vertices_all_standard w150D6Packet0220_planes_all w150D6Packet0220_pairs_all w150D6Packet0220_volumes_all, rfl⟩

theorem w150D6Packet0220_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0220) 32651735040000000000000 66445056000 = true := by decide +kernel


end Goldbach.DS7.Finite
