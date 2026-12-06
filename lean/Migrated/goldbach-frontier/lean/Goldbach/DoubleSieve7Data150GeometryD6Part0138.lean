import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part033
import Goldbach.DoubleSieve7Data150MassD6Part034
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0138Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12610, 13096, 14071, 14474, 15828, 19921], 25⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 5, 7], ![0, 1, 2, 3, 8, 6], ![0, 1, 9, 3, 8, 6], ![0, 1, 9, 10, 8, 6], ![0, 1, 9, 10, 11, 6], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 7], ![0, 1, 9, 3, 5, 7], ![0, 1, 9, 11, 6, 7], ![0, 1, 9, 11, 12, 7], ![0, 1, 9, 13, 4, 5], ![0, 1, 9, 13, 14, 5], ![0, 1, 9, 14, 5, 7], ![0, 1, 9, 14, 12, 7], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 3, 6, 7], ![0, 15, 2, 3, 5, 7], ![0, 15, 2, 3, 8, 6], ![0, 15, 16, 3, 4, 5], ![0, 15, 16, 3, 6, 7], ![0, 15, 16, 3, 5, 7], ![0, 15, 16, 17, 3, 4], ![0, 15, 16, 18, 6, 7], ![0, 15, 19, 2, 6, 7], ![0, 15, 19, 2, 8, 6], ![0, 15, 19, 18, 6, 7], ![0, 20, 1, 2, 6, 7], ![0, 20, 1, 2, 8, 6], ![0, 20, 1, 11, 6, 7], ![0, 20, 1, 11, 12, 7], ![0, 20, 1, 10, 8, 6], ![0, 20, 1, 10, 11, 6], ![0, 20, 19, 2, 6, 7], ![0, 20, 19, 2, 8, 6], ![0, 20, 19, 18, 6, 7], ![0, 20, 21, 11, 6, 7], ![0, 20, 21, 11, 12, 7], ![0, 20, 21, 18, 6, 7], ![0, 22, 1, 9, 13, 14], ![0, 22, 1, 9, 11, 12], ![0, 22, 1, 9, 14, 12], ![0, 22, 1, 9, 10, 11], ![0, 22, 20, 1, 11, 12], ![0, 22, 20, 1, 10, 11], ![0, 22, 20, 21, 11, 12], ![0, 22, 23, 1, 13, 14]], [
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨27900, 0⟩⟩, [0, 16], [1, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0, 16, 20], [2, 18, 22]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨25, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46872, 0⟩⟩, [0, 1, 2, 16, 17, 18], [3, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 966⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 205⟩, ⟨0, 374⟩, ⟨0, 221⟩, ⟨0, 221⟩], ⟨0, 638316⟩⟩, [0, 1, 2, 3], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 1932⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩], ⟨0, 37944⟩⟩, [1, 17], [2, 18]⟩,
      ⟨⟨![⟨241, 0⟩, ⟨241, 0⟩, ⟨176, 0⟩, ⟨0, 0⟩, ⟨221, 0⟩], ⟨488442, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨0, 32⟩, ⟨0, 45⟩, ⟨0, 221⟩, ⟨0, 0⟩], ⟨0, 133452⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨390, 0⟩, ⟨341, 0⟩, ⟨510, 0⟩, ⟨221, 0⟩, ⟨510, 0⟩], ⟨1112616, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨41, 0⟩, ⟨102, 0⟩, ⟨17, 0⟩, ⟨102, 0⟩], ⟨192168, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨3252, 0⟩, ⟨2732, 0⟩, ⟨1887, 0⟩, ⟨0, 1105⟩, ⟨2652, 0⟩], ⟨5194044, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 6686⟩, ⟨0, 5945⟩, ⟨0, 10846⟩, ⟨0, 6409⟩, ⟨0, 10166⟩], ⟨0, 22703976⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 202⟩, ⟨0, 410⟩, ⟨0, 527⟩, ⟨0, 663⟩, ⟨0, 442⟩], ⟨0, 1276632⟩⟩, [7, 8, 9, 10], [11, 14, 15]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 247⟩, ⟨0, 255⟩, ⟨0, 187⟩, ⟨0, 255⟩], ⟨0, 641682⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 70308⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 29⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 75888⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨0, 41⟩, ⟨0, 15⟩, ⟨0, 104⟩, ⟨0, 0⟩], ⟨0, 78336⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨0, 29⟩, ⟨34, 0⟩], ⟨37944, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨3808, 0⟩, ⟨2040, 0⟩, ⟨233, 0⟩, ⟨0, 4823⟩, ⟨1768, 0⟩], ⟨1480428, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17460⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24444⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨529, 0⟩, ⟨240, 0⟩, ⟨376, 0⟩, ⟨104, 0⟩, ⟨529, 0⟩], ⟨997884, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩, ⟨38, 0⟩, ⟨13, 0⟩], ⟨65448, 0⟩⟩, [20, 21, 22], [23]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨30, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩, ⟨38, 0⟩], ⟨93348, 0⟩⟩, [20, 21, 22], [24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17460⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 255⟩, ⟨0, 287⟩, ⟨0, 223⟩, ⟨0, 323⟩], ⟨0, 793458⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 55404⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [25, 28, 34], [26, 29, 35]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨22, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨75492, 0⟩⟩, [25, 26, 34, 35], [27, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 104⟩, ⟨0, 273⟩, ⟨0, 221⟩, ⟨0, 120⟩], ⟨0, 412884⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 9894⟩⟩, [28, 29], [32, 33]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨46476, 0⟩⟩, [28, 29, 30, 31, 32, 33, 37, 38], [34, 35, 36, 39]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨29016, 0⟩⟩, [28, 29, 30, 31, 32, 33], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 208⟩, ⟨0, 325⟩, ⟨0, 663⟩, ⟨0, 240⟩], ⟨0, 825768⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨18822, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 104⟩, ⟨0, 117⟩, ⟨0, 221⟩, ⟨0, 72⟩], ⟨0, 294156⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17460⟩⟩, [34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 34⟩], ⟨0, 92952⟩⟩, [37], [38]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨72240, 0⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨19938, 0⟩⟩, [40], [42]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [40, 41, 42], [43]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨77820, 0⟩⟩, [40, 41, 42, 43], [44, 45, 46]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 39876⟩⟩, [40, 41, 42, 43], [47]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 9⟩, ⟨0, 17⟩], ⟨0, 38910⟩⟩, [41], [42]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 5⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨18, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨77820, 0⟩⟩, [44, 45], [46]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 48804⟩⟩, [44, 45, 46], [47]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 14, 14, 15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [17, 14, 14, 15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 14, 15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [16, 18, 18, 19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [18, 18, 19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [20, 21, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [21, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [22, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [0, 1, 2, 23, 23, 23, 23, 23, 6, 6, 6, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [8, 2, 23, 23, 23, 23, 23, 6, 6, 6, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [2, 23, 23, 23, 23, 23, 6, 6, 6, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [23, 23, 23, 23, 23, 6, 6, 6, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [26, 1, 27, 28, 29, 29, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [30, 27, 28, 29, 29, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [27, 28, 29, 29, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [31, 29, 29, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [29, 29, 29, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [32, 33, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [33, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25], [32, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [39, 40, 40, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [40, 40, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [41, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38], [32, 33, 42, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38], [33, 42, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38], [42, 42, 42, 38, 38, 38, 38, 38, 38, 38, 38], [43, 36, 38, 38, 38, 38, 38, 38, 38, 38], [36, 38, 38, 38, 38, 38, 38, 38, 38], [38, 38, 38, 38, 38, 38, 38, 38], [44, 45, 46, 47, 47, 47, 48], [49, 46, 47, 47, 47, 48], [46, 47, 47, 47, 48], [47, 47, 47, 48], [50, 51, 52], [51, 52], [52], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0197 w150MassD6Chunk0197_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0198 w150MassD6Chunk0198_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0199 w150MassD6Chunk0199_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0200 w150MassD6Chunk0200_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583304921927209775325631482611879818783025177765711158706176⟩

theorem w150D6Packet0138_misc : w150D6Packet0138Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0138_vertices01 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices02 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices03 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices04 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices05 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices06 : sliceAll w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 20 4 = true := by
  decide +kernel

theorem w150D6Packet0138_vertices_all : sliceLedger w150D6Packet0138Packet.geometry.vertices (fastVertexTest w150D6Packet0138Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0138_vertices01, w150D6Packet0138_vertices02, w150D6Packet0138_vertices03, w150D6Packet0138_vertices04, w150D6Packet0138_vertices05, w150D6Packet0138_vertices06] <;> decide

theorem w150D6Packet0138_vertices_all_standard : sliceLedger w150D6Packet0138Packet.geometry.vertices (w150D6Packet0138Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0138_vertices_all

theorem w150D6Packet0138_planes01 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes02 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes03 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes04 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes05 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes06 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes07 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes08 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes09 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes10 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes11 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes12 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes13 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes14 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes15 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes16 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes17 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0138_planes18 : sliceAll w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 51 2 = true := by
  decide +kernel

theorem w150D6Packet0138_planes_all : sliceLedger w150D6Packet0138Packet.geometry.planes (fun G => G.check w150D6Packet0138Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0138_planes01, w150D6Packet0138_planes02, w150D6Packet0138_planes03, w150D6Packet0138_planes04, w150D6Packet0138_planes05, w150D6Packet0138_planes06, w150D6Packet0138_planes07, w150D6Packet0138_planes08, w150D6Packet0138_planes09, w150D6Packet0138_planes10, w150D6Packet0138_planes11, w150D6Packet0138_planes12, w150D6Packet0138_planes13, w150D6Packet0138_planes14, w150D6Packet0138_planes15, w150D6Packet0138_planes16, w150D6Packet0138_planes17, w150D6Packet0138_planes18] <;> decide

theorem w150D6Packet0138_pairs01 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs02 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs03 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs04 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs05 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs06 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs07 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs08 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs09 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs10 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs11 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs12 : sliceAll (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0138_pairs_all : sliceLedger (List.range w150D6Packet0138Packet.geometry.faces.length) w150D6Packet0138Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0138_pairs01, w150D6Packet0138_pairs02, w150D6Packet0138_pairs03, w150D6Packet0138_pairs04, w150D6Packet0138_pairs05, w150D6Packet0138_pairs06, w150D6Packet0138_pairs07, w150D6Packet0138_pairs08, w150D6Packet0138_pairs09, w150D6Packet0138_pairs10, w150D6Packet0138_pairs11, w150D6Packet0138_pairs12] <;> decide

theorem w150D6Packet0138_volumes01 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes02 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes03 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes04 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes05 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes06 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes07 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes08 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes09 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes10 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes11 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes12 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes13 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes14 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes15 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes16 : sliceAll (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0138_volumes_all : sliceLedger (List.finRange w150D6Packet0138Packet.masses.length) (w150D6Packet0138Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0138_volumes01, w150D6Packet0138_volumes02, w150D6Packet0138_volumes03, w150D6Packet0138_volumes04, w150D6Packet0138_volumes05, w150D6Packet0138_volumes06, w150D6Packet0138_volumes07, w150D6Packet0138_volumes08, w150D6Packet0138_volumes09, w150D6Packet0138_volumes10, w150D6Packet0138_volumes11, w150D6Packet0138_volumes12, w150D6Packet0138_volumes13, w150D6Packet0138_volumes14, w150D6Packet0138_volumes15, w150D6Packet0138_volumes16] <;> decide

def w150D6Packet0138 : List (ChamberPacket 5) := [w150D6Packet0138Packet]

theorem w150D6Packet0138_checked : w150D6Packet0138.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0138_misc w150D6Packet0138_vertices_all_standard w150D6Packet0138_planes_all w150D6Packet0138_pairs_all w150D6Packet0138_volumes_all, rfl⟩

theorem w150D6Packet0138_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0138) 32651735040000000000000 1713480504300 = true := by decide +kernel


end Goldbach.DS7.Finite
