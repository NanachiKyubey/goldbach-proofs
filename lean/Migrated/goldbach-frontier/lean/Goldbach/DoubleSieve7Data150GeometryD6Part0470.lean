import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part133
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0470Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9200, 10450, 12230, 13256, 13376, 13488], 20⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 5, 7], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 6, 5, 11], ![0, 1, 9, 6, 5, 11], ![0, 1, 9, 5, 12, 11], ![0, 1, 9, 5, 7, 12], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 3, 6, 5], ![0, 13, 10, 6, 5, 11], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 3, 6], ![0, 13, 14, 15, 6, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 14, 10, 3, 4], ![0, 14, 1, 2, 3, 4], ![0, 14, 1, 2, 4, 8], ![0, 14, 1, 10, 3, 4], ![0, 14, 17, 1, 2, 8], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 3, 6, 5], ![0, 14, 2, 4, 5, 7], ![0, 14, 2, 4, 8, 7], ![0, 14, 2, 9, 6, 5], ![0, 14, 2, 9, 5, 7], ![0, 14, 18, 2, 3, 6], ![0, 14, 18, 2, 9, 6], ![0, 14, 18, 15, 3, 6], ![0, 14, 18, 9, 6, 5], ![0, 14, 18, 9, 5, 7], ![0, 14, 18, 15, 6, 5], ![0, 14, 18, 15, 16, 5], ![0, 14, 18, 16, 5, 7], ![0, 14, 18, 16, 19, 7], ![0, 14, 17, 2, 8, 7], ![0, 14, 17, 2, 9, 7], ![0, 14, 17, 18, 2, 9], ![0, 14, 17, 18, 9, 7], ![0, 14, 17, 18, 19, 7]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2712⟩⟩, [0, 2, 3, 6, 12], [1, 4, 5, 7, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10992⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 54384⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩], ⟨432, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨35256, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18696, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 45⟩], ⟨0, 51012⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 90⟩], ⟨0, 133044⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨23, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨66228, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 43632⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 21624⟩⟩, [15, 25, 27, 28, 40], [16, 26, 29, 30, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 6312⟩⟩, [15, 16, 25, 26, 27, 28, 29, 30, 40, 41], [17, 31, 32, 33, 42]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 7⟩], ⟨0, 22944⟩⟩, [15, 16, 25, 26, 27, 28, 29, 30, 40, 41], [18, 19, 34, 35, 36, 37, 38, 39, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [17, 31, 32, 33, 42], [18, 19, 34, 35, 36, 37, 38, 39, 43, 44]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩], ⟨0, 23604⟩⟩, [18, 34, 35, 36, 43], [19, 37, 38, 39, 44]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨7056, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 17616⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨15792, 0⟩⟩, [21, 22, 23], [24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 16⟩, ⟨0, 23⟩], ⟨0, 54192⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 95⟩, ⟨0, 97⟩, ⟨0, 64⟩, ⟨0, 79⟩], ⟨0, 227184⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 22⟩, ⟨0, 14⟩, ⟨0, 7⟩], ⟨0, 37800⟩⟩, [25, 26, 27, 28, 29, 30], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨77, 0⟩, ⟨73, 0⟩, ⟨50, 0⟩, ⟨77, 0⟩], ⟨205512, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨43, 0⟩, ⟨35, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩], ⟨107592, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 25200⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 48⟩, ⟨0, 1⟩], ⟨0, 107856⟩⟩, [31, 32], [33]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [31, 32, 33], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 95340⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨0, 142⟩, ⟨0, 193⟩, ⟨0, 191⟩, ⟨0, 192⟩, ⟨0, 145⟩], ⟨0, 507024⟩⟩, [34, 35], [36, 37]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨122808, 0⟩⟩, [34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 23⟩], ⟨0, 59472⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 69⟩, ⟨0, 75⟩, ⟨0, 72⟩, ⟨0, 28⟩], ⟨0, 150864⟩⟩, [38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 4, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 4, 7, 7, 7, 7, 7, 6, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [4, 7, 7, 7, 7, 7, 6, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [7, 7, 7, 7, 7, 6, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 16, 16, 17, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 17, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [18, 18, 17, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 17, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [20, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [21, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [14, 24, 24, 25, 25, 15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [24, 24, 25, 25, 15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [27, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [28, 15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [15, 15, 15, 16, 16, 16, 16, 16, 16, 26, 26, 26, 26, 26], [29, 30, 18, 18, 18, 18, 18, 18, 31, 31, 31, 31, 31], [30, 18, 18, 18, 18, 18, 18, 31, 31, 31, 31, 31], [18, 18, 18, 18, 18, 18, 31, 31, 31, 31, 31], [32, 33, 33, 19, 19, 34, 34, 34, 34, 34], [33, 33, 19, 19, 34, 34, 34, 34, 34], [19, 35, 35, 34, 34, 34, 34, 34], [35, 35, 34, 34, 34, 34, 34], [36, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34], [14, 15, 16, 16], [15, 16, 16], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0795 w150MassD6Chunk0795_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0796 w150MassD6Chunk0796_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0797 w150MassD6Chunk0797_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980438373580805535430294670115510720724983116110127058690028241878428262888901613453312⟩

theorem w150D6Packet0470_misc : w150D6Packet0470Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0470_vertices01 : sliceAll w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0470_vertices02 : sliceAll w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0470_vertices03 : sliceAll w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0470_vertices04 : sliceAll w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0470_vertices05 : sliceAll w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0470_vertices_all : sliceLedger w150D6Packet0470Packet.geometry.vertices (fastVertexTest w150D6Packet0470Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0470_vertices01, w150D6Packet0470_vertices02, w150D6Packet0470_vertices03, w150D6Packet0470_vertices04, w150D6Packet0470_vertices05] <;> decide

theorem w150D6Packet0470_vertices_all_standard : sliceLedger w150D6Packet0470Packet.geometry.vertices (w150D6Packet0470Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0470_vertices_all

theorem w150D6Packet0470_planes01 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes02 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes03 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes04 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes05 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes06 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes07 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes08 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes09 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes10 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes11 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes12 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0470_planes13 : sliceAll w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0470_planes_all : sliceLedger w150D6Packet0470Packet.geometry.planes (fun G => G.check w150D6Packet0470Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0470_planes01, w150D6Packet0470_planes02, w150D6Packet0470_planes03, w150D6Packet0470_planes04, w150D6Packet0470_planes05, w150D6Packet0470_planes06, w150D6Packet0470_planes07, w150D6Packet0470_planes08, w150D6Packet0470_planes09, w150D6Packet0470_planes10, w150D6Packet0470_planes11, w150D6Packet0470_planes12, w150D6Packet0470_planes13] <;> decide

theorem w150D6Packet0470_pairs01 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs02 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs03 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs04 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs05 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs06 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs07 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs08 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs09 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs10 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs11 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs12 : sliceAll (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0470_pairs_all : sliceLedger (List.range w150D6Packet0470Packet.geometry.faces.length) w150D6Packet0470Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0470_pairs01, w150D6Packet0470_pairs02, w150D6Packet0470_pairs03, w150D6Packet0470_pairs04, w150D6Packet0470_pairs05, w150D6Packet0470_pairs06, w150D6Packet0470_pairs07, w150D6Packet0470_pairs08, w150D6Packet0470_pairs09, w150D6Packet0470_pairs10, w150D6Packet0470_pairs11, w150D6Packet0470_pairs12] <;> decide

theorem w150D6Packet0470_volumes01 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes02 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes03 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes04 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes05 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes06 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes07 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes08 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes09 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes10 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes11 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes12 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes13 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes14 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes15 : sliceAll (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0470_volumes_all : sliceLedger (List.finRange w150D6Packet0470Packet.masses.length) (w150D6Packet0470Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0470_volumes01, w150D6Packet0470_volumes02, w150D6Packet0470_volumes03, w150D6Packet0470_volumes04, w150D6Packet0470_volumes05, w150D6Packet0470_volumes06, w150D6Packet0470_volumes07, w150D6Packet0470_volumes08, w150D6Packet0470_volumes09, w150D6Packet0470_volumes10, w150D6Packet0470_volumes11, w150D6Packet0470_volumes12, w150D6Packet0470_volumes13, w150D6Packet0470_volumes14, w150D6Packet0470_volumes15] <;> decide

def w150D6Packet0470 : List (ChamberPacket 5) := [w150D6Packet0470Packet]

theorem w150D6Packet0470_checked : w150D6Packet0470.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0470_misc w150D6Packet0470_vertices_all_standard w150D6Packet0470_planes_all w150D6Packet0470_pairs_all w150D6Packet0470_volumes_all, rfl⟩

theorem w150D6Packet0470_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0470) 32651735040000000000000 4994841600 = true := by decide +kernel


end Goldbach.DS7.Finite
