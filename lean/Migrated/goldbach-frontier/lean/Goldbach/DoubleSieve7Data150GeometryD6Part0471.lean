import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part133
import Goldbach.DoubleSieve7Data150MassD6Part134
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0471Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10232, 11476, 13372, 14600, 14680, 14840], 22⟩, [⟨![456, 562, 562, 672, 672, 676], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 10, 11, 12, 8], ![0, 1, 10, 11, 8, 5], ![0, 1, 10, 13, 12, 8], ![0, 1, 10, 13, 7, 8], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 7, 4, 5], ![0, 1, 14, 9, 6, 4], ![0, 1, 14, 9, 7, 4], ![0, 1, 14, 10, 13, 7], ![0, 1, 14, 10, 7, 4], ![0, 15, 1, 10, 11, 12], ![0, 15, 1, 10, 13, 12], ![0, 15, 1, 14, 10, 13], ![0, 15, 16, 1, 11, 12], ![0, 17, 14, 9, 6, 4], ![0, 17, 14, 9, 7, 4], ![0, 17, 14, 10, 13, 7], ![0, 17, 14, 10, 7, 4], ![0, 17, 15, 14, 10, 13], ![0, 17, 15, 10, 13, 7], ![0, 17, 15, 10, 7, 4], ![0, 17, 15, 18, 10, 4], ![0, 17, 15, 19, 7, 4], ![0, 17, 15, 19, 18, 4], ![0, 15, 16, 11, 12, 8], ![0, 15, 16, 11, 8, 5], ![0, 15, 16, 20, 11, 5], ![0, 15, 16, 21, 8, 5], ![0, 15, 16, 21, 20, 5], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 11, 8, 5], ![0, 15, 10, 13, 12, 8], ![0, 15, 10, 13, 7, 8], ![0, 15, 10, 7, 8, 5], ![0, 15, 10, 7, 4, 5], ![0, 15, 18, 20, 11, 5], ![0, 15, 18, 10, 11, 5], ![0, 15, 18, 10, 4, 5], ![0, 15, 19, 21, 8, 5], ![0, 15, 19, 21, 20, 5], ![0, 15, 19, 7, 8, 5], ![0, 15, 19, 7, 4, 5], ![0, 15, 19, 18, 20, 5], ![0, 15, 19, 18, 4, 5]], [
      ⟨⟨![⟨0, 22⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 10032⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨1368, 0⟩⟩, [0, 1, 4, 12, 20], [2, 3, 5, 13, 21]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨0, 48⟩], ⟨22800, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 20, 21], [6, 7, 8, 9, 10, 11, 14, 15, 22, 23]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨0, 1⟩], ⟨54384, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23], [16, 17, 18, 19, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 85968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 82⟩, ⟨82, 0⟩], ⟨0, 56088⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 18696⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 2712⟩⟩, [6, 8, 9, 14, 22], [7, 10, 11, 15, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 37968⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨16, 0⟩, ⟨0, 1⟩], ⟨10992, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 25⟩, ⟨0, 1⟩], ⟨0, 35256⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 84⟩, ⟨41, 0⟩], ⟨0, 86352⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 14⟩], ⟨0, 13536⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 1⟩], ⟨9864, 0⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨13536, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 141240⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 9444⟩⟩, [16, 17, 18, 19, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 39036⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 32376⟩⟩, [25, 30, 35, 37, 38], [26, 31, 36, 39, 40]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4044⟩⟩, [25, 26, 30, 31, 35, 36, 37, 38, 39, 40], [27, 32, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 10⟩, ⟨0, 12⟩], ⟨0, 32376⟩⟩, [25, 26, 30, 31, 35, 36, 37, 38, 39, 40], [28, 29, 33, 34, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [27, 32, 41, 42, 43], [28, 29, 33, 34, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [28, 33, 44, 46, 47], [29, 34, 45, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨12, 0⟩], ⟨24240, 0⟩⟩, [30, 31, 32, 33, 34], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨8064, 0⟩⟩, [30, 31, 32, 33, 34], [41, 42, 43]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 37⟩, ⟨0, 35⟩, ⟨0, 36⟩, ⟨0, 36⟩], ⟨0, 105264⟩⟩, [30, 31, 32, 33, 34], [44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩, ⟨0, 2⟩], ⟨24240, 0⟩⟩, [35, 36], [37, 38]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 135⟩, ⟨0, 129⟩, ⟨0, 128⟩, ⟨0, 132⟩], ⟨0, 380544⟩⟩, [35, 36], [39, 40]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 123⟩, ⟨0, 117⟩, ⟨0, 115⟩, ⟨0, 123⟩], ⟨0, 348168⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨0, 378⟩, ⟨0, 528⟩, ⟨0, 510⟩, ⟨0, 425⟩, ⟨0, 396⟩], ⟨0, 1307436⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨126, 0⟩, ⟨132, 0⟩, ⟨43, 0⟩, ⟨36, 0⟩], ⟨198084, 0⟩⟩, [41], [42, 43]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 83⟩, ⟨0, 132⟩], ⟨0, 198564⟩⟩, [42, 48], [43, 49]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 0⟩, ⟨24, 0⟩, ⟨0, 62⟩, ⟨12, 0⟩], ⟨0, 65256⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨40, 0⟩], ⟨33636, 0⟩⟩, [44, 45], [48, 49]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨44, 0⟩], ⟨39036, 0⟩⟩, [46], [47]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 11, 11, 12, 12, 13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 12, 12, 13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 10, 10, 13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [15, 13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 13, 13, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [16, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [1, 3, 3, 5, 7, 7, 7, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [3, 3, 5, 7, 7, 7, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [10, 5, 7, 7, 7, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [5, 7, 7, 7, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 24, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [23, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [25, 25, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [22, 30, 30, 31, 31, 23, 23, 23, 24, 24, 24, 24, 24, 24], [30, 30, 31, 31, 23, 23, 23, 24, 24, 24, 24, 24, 24], [32, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [33, 23, 23, 23, 24, 24, 24, 24, 24, 24], [23, 23, 23, 24, 24, 24, 24, 24, 24], [34, 34, 25, 25, 25, 25, 25, 25], [35, 25, 25, 25, 25, 25, 25], [25, 25, 25, 25, 25, 25], [26, 36, 36, 37, 37], [36, 36, 37, 37], [38, 26, 26], [26, 26], [35], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0798 w150MassD6Chunk0798_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0799 w150MassD6Chunk0799_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0800 w150MassD6Chunk0800_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980438373580805535430294670115510720727906119384788864526435572858234601260079887941632⟩

theorem w150D6Packet0471_misc : w150D6Packet0471Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0471_vertices01 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices02 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices03 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices04 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices05 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices06 : sliceAll w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0471_vertices_all : sliceLedger w150D6Packet0471Packet.geometry.vertices (fastVertexTest w150D6Packet0471Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0471_vertices01, w150D6Packet0471_vertices02, w150D6Packet0471_vertices03, w150D6Packet0471_vertices04, w150D6Packet0471_vertices05, w150D6Packet0471_vertices06] <;> decide

theorem w150D6Packet0471_vertices_all_standard : sliceLedger w150D6Packet0471Packet.geometry.vertices (w150D6Packet0471Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0471_vertices_all

theorem w150D6Packet0471_planes01 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes02 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes03 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes04 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes05 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes06 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes07 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes08 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes09 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes10 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes11 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes12 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes13 : sliceAll w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0471_planes_all : sliceLedger w150D6Packet0471Packet.geometry.planes (fun G => G.check w150D6Packet0471Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0471_planes01, w150D6Packet0471_planes02, w150D6Packet0471_planes03, w150D6Packet0471_planes04, w150D6Packet0471_planes05, w150D6Packet0471_planes06, w150D6Packet0471_planes07, w150D6Packet0471_planes08, w150D6Packet0471_planes09, w150D6Packet0471_planes10, w150D6Packet0471_planes11, w150D6Packet0471_planes12, w150D6Packet0471_planes13] <;> decide

theorem w150D6Packet0471_pairs01 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs02 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs03 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs04 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs05 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs06 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs07 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs08 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs09 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs10 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs11 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs12 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs13 : sliceAll (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0471_pairs_all : sliceLedger (List.range w150D6Packet0471Packet.geometry.faces.length) w150D6Packet0471Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0471_pairs01, w150D6Packet0471_pairs02, w150D6Packet0471_pairs03, w150D6Packet0471_pairs04, w150D6Packet0471_pairs05, w150D6Packet0471_pairs06, w150D6Packet0471_pairs07, w150D6Packet0471_pairs08, w150D6Packet0471_pairs09, w150D6Packet0471_pairs10, w150D6Packet0471_pairs11, w150D6Packet0471_pairs12, w150D6Packet0471_pairs13] <;> decide

theorem w150D6Packet0471_volumes01 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes02 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes03 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes04 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes05 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes06 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes07 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes08 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes09 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes10 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes11 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes12 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes13 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes14 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes15 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes16 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes17 : sliceAll (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0471_volumes_all : sliceLedger (List.finRange w150D6Packet0471Packet.masses.length) (w150D6Packet0471Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0471_volumes01, w150D6Packet0471_volumes02, w150D6Packet0471_volumes03, w150D6Packet0471_volumes04, w150D6Packet0471_volumes05, w150D6Packet0471_volumes06, w150D6Packet0471_volumes07, w150D6Packet0471_volumes08, w150D6Packet0471_volumes09, w150D6Packet0471_volumes10, w150D6Packet0471_volumes11, w150D6Packet0471_volumes12, w150D6Packet0471_volumes13, w150D6Packet0471_volumes14, w150D6Packet0471_volumes15, w150D6Packet0471_volumes16, w150D6Packet0471_volumes17] <;> decide

def w150D6Packet0471 : List (ChamberPacket 5) := [w150D6Packet0471Packet]

theorem w150D6Packet0471_checked : w150D6Packet0471.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0471_misc w150D6Packet0471_vertices_all_standard w150D6Packet0471_planes_all w150D6Packet0471_pairs_all w150D6Packet0471_volumes_all, rfl⟩

theorem w150D6Packet0471_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0471) 32651735040000000000000 7875763200 = true := by decide +kernel


end Goldbach.DS7.Finite
