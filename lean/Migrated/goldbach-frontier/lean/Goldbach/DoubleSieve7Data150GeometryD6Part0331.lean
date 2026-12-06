import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part093
import Goldbach.DoubleSieve7Data150MassD6Part094
import Goldbach.DoubleSieve7Data150MassD6Part095
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0331Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10614, 11684, 12938, 12998, 14828, 16138], 22⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 9, 4], ![0, 1, 8, 3, 10, 9], ![0, 1, 8, 7, 3, 4], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 11, 5], ![0, 1, 3, 6, 11, 5], ![0, 1, 3, 6, 12, 11], ![0, 1, 3, 10, 9, 11], ![0, 1, 3, 10, 12, 11], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 3, 4], ![0, 13, 14, 15, 16, 2], ![0, 13, 15, 2, 3, 6], ![0, 13, 15, 2, 7, 3], ![0, 13, 15, 17, 2, 6], ![0, 13, 15, 17, 16, 2], ![0, 13, 15, 17, 3, 6], ![0, 18, 1, 3, 6, 12], ![0, 18, 1, 3, 10, 12], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 3], ![0, 18, 1, 8, 3, 10], ![0, 18, 1, 8, 7, 3], ![0, 18, 17, 1, 6, 12], ![0, 18, 17, 1, 2, 6], ![0, 18, 17, 19, 1, 2], ![0, 18, 17, 19, 16, 2], ![0, 18, 17, 20, 1, 12], ![0, 18, 17, 20, 19, 1], ![0, 18, 17, 3, 6, 12], ![0, 18, 17, 3, 10, 12], ![0, 18, 17, 20, 10, 12], ![0, 18, 15, 2, 3, 6], ![0, 18, 15, 2, 7, 3], ![0, 18, 15, 17, 2, 6], ![0, 18, 15, 17, 16, 2], ![0, 18, 15, 17, 3, 6], ![0, 21, 14, 15, 16, 2], ![0, 21, 18, 15, 16, 2], ![0, 21, 18, 19, 1, 2], ![0, 21, 18, 19, 16, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [0, 6, 7, 12], [1, 8, 9, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨17, 0⟩, ⟨47, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 8340⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 8, 9], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 1188⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [3, 6, 7], [4, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨32, 0⟩], ⟨1416, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨158, 0⟩, ⟨0, 0⟩, ⟨0, 735⟩, ⟨833, 0⟩, ⟨0, 1470⟩], ⟨0, 851112⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31788⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [12, 13, 14], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 36048⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨156696, 0⟩⟩, [15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨110184, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 112008⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [16, 17], [20]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 113832⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 15⟩], ⟨26952, 0⟩⟩, [21, 23, 24], [22, 25, 26]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨769, 0⟩], ⟨539208, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨58968, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 48456⟩⟩, [21, 22, 23, 24, 25, 26, 36, 37], [27, 28, 29, 30, 31, 32, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [21, 22, 23, 24, 25, 26], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 1⟩, ⟨0, 33⟩, ⟨15, 0⟩], ⟨0, 26952⟩⟩, [21, 22, 23, 24, 25, 26], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 63048⟩⟩, [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨1568, 0⟩, ⟨833, 0⟩, ⟨833, 0⟩, ⟨833, 0⟩], ⟨2345160, 0⟩⟩, [23, 36], [24, 37]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 1568⟩, ⟨0, 833⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 2403528⟩⟩, [27, 28, 38], [29, 30, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 69960⟩⟩, [27, 28], [31, 32]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨32, 0⟩, ⟨33, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨69960, 0⟩⟩, [27, 28, 29, 30, 31, 32], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨359, 0⟩, ⟨0, 393⟩, ⟨735, 0⟩], ⟨442296, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 735⟩], ⟨0, 442296⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 49⟩], ⟨0, 50988⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨0, 1568⟩, ⟨0, 81⟩, ⟨0, 1585⟩, ⟨0, 833⟩], ⟨0, 2345160⟩⟩, [36, 37], [40]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨1568, 0⟩, ⟨1585, 0⟩, ⟨81, 0⟩, ⟨833, 0⟩], ⟨2403528, 0⟩⟩, [38, 39], [40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨1800, 0⟩⟩, [41], [42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 432⟩⟩, [42], [43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [43], [44]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [10, 0, 0, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [11, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [0, 13, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [13, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [18, 18, 18, 18, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [19, 20, 20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [20, 20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [22, 23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [31, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [32, 27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [27, 27, 27, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30], [33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [38, 39, 39, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [39, 39, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [40, 36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [36, 36, 36, 37, 37, 37, 37, 37, 30, 30, 30, 30], [41, 42, 43, 43, 43, 43, 43, 30, 30, 30, 30], [42, 43, 43, 43, 43, 43, 30, 30, 30, 30], [43, 43, 43, 43, 43, 30, 30, 30, 30], [31, 27, 27, 44, 30, 30, 30, 30], [27, 27, 44, 30, 30, 30, 30], [34, 45, 30, 30, 30, 30], [45, 30, 30, 30, 30], [30, 30, 30, 30], [46, 46, 46], [47, 47], [48], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0558 w150MassD6Chunk0558_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0559 w150MassD6Chunk0559_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0560 w150MassD6Chunk0560_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0561 w150MassD6Chunk0561_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0562 w150MassD6Chunk0562_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0563 w150MassD6Chunk0563_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0564 w150MassD6Chunk0564_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0565 w150MassD6Chunk0565_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0566 w150MassD6Chunk0566_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043674923051597970080901277083607118083696623616⟩

theorem w150D6Packet0331_misc : w150D6Packet0331Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0331_vertices01 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices02 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices03 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices04 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices05 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices06 : sliceAll w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0331_vertices_all : sliceLedger w150D6Packet0331Packet.geometry.vertices (fastVertexTest w150D6Packet0331Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_vertices01, w150D6Packet0331_vertices02, w150D6Packet0331_vertices03, w150D6Packet0331_vertices04, w150D6Packet0331_vertices05, w150D6Packet0331_vertices06] <;> decide

theorem w150D6Packet0331_vertices_all_standard : sliceLedger w150D6Packet0331Packet.geometry.vertices (w150D6Packet0331Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0331_vertices_all

theorem w150D6Packet0331_planes01 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes02 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes03 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes04 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes05 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes06 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes07 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes08 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes09 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes10 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes11 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes12 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes13 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes14 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes15 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes16 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0331_planes17 : sliceAll w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 48 1 = true := by
  decide +kernel

theorem w150D6Packet0331_planes_all : sliceLedger w150D6Packet0331Packet.geometry.planes (fun G => G.check w150D6Packet0331Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_planes01, w150D6Packet0331_planes02, w150D6Packet0331_planes03, w150D6Packet0331_planes04, w150D6Packet0331_planes05, w150D6Packet0331_planes06, w150D6Packet0331_planes07, w150D6Packet0331_planes08, w150D6Packet0331_planes09, w150D6Packet0331_planes10, w150D6Packet0331_planes11, w150D6Packet0331_planes12, w150D6Packet0331_planes13, w150D6Packet0331_planes14, w150D6Packet0331_planes15, w150D6Packet0331_planes16, w150D6Packet0331_planes17] <;> decide

theorem w150D6Packet0331_pairs01 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs02 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs03 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs04 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs05 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs06 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs07 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs08 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs09 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs10 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs11 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs12 : sliceAll (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0331_pairs_all : sliceLedger (List.range w150D6Packet0331Packet.geometry.faces.length) w150D6Packet0331Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_pairs01, w150D6Packet0331_pairs02, w150D6Packet0331_pairs03, w150D6Packet0331_pairs04, w150D6Packet0331_pairs05, w150D6Packet0331_pairs06, w150D6Packet0331_pairs07, w150D6Packet0331_pairs08, w150D6Packet0331_pairs09, w150D6Packet0331_pairs10, w150D6Packet0331_pairs11, w150D6Packet0331_pairs12] <;> decide

theorem w150D6Packet0331_volumes01 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes02 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes03 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes04 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes05 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes06 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes07 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes08 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes09 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes10 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes11 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes12 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes13 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes14 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes15 : sliceAll (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0331_volumes_all : sliceLedger (List.finRange w150D6Packet0331Packet.masses.length) (w150D6Packet0331Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0331_volumes01, w150D6Packet0331_volumes02, w150D6Packet0331_volumes03, w150D6Packet0331_volumes04, w150D6Packet0331_volumes05, w150D6Packet0331_volumes06, w150D6Packet0331_volumes07, w150D6Packet0331_volumes08, w150D6Packet0331_volumes09, w150D6Packet0331_volumes10, w150D6Packet0331_volumes11, w150D6Packet0331_volumes12, w150D6Packet0331_volumes13, w150D6Packet0331_volumes14, w150D6Packet0331_volumes15] <;> decide

def w150D6Packet0331 : List (ChamberPacket 5) := [w150D6Packet0331Packet]

theorem w150D6Packet0331_checked : w150D6Packet0331.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0331_misc w150D6Packet0331_vertices_all_standard w150D6Packet0331_planes_all w150D6Packet0331_pairs_all w150D6Packet0331_volumes_all, rfl⟩

theorem w150D6Packet0331_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0331) 32651735040000000000000 49548153600 = true := by decide +kernel


end Goldbach.DS7.Finite
