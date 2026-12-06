import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part062
import Goldbach.DoubleSieve7Data150MassD6Part063
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0248Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10590, 11700, 12978, 13086, 14652, 16194], 22⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 1, 3, 11, 9, 8], ![0, 1, 3, 11, 10, 8], ![0, 1, 12, 6, 5, 8], ![0, 1, 12, 6, 10, 8], ![0, 1, 12, 7, 6, 5], ![0, 13, 12, 6, 5, 8], ![0, 13, 12, 6, 10, 8], ![0, 13, 12, 7, 6, 5], ![0, 13, 14, 15, 16, 12], ![0, 13, 15, 12, 6, 10], ![0, 13, 15, 12, 7, 6], ![0, 13, 15, 17, 12, 10], ![0, 13, 15, 17, 16, 12], ![0, 13, 15, 17, 6, 10], ![0, 18, 1, 3, 6, 10], ![0, 18, 1, 3, 11, 10], ![0, 18, 1, 12, 6, 10], ![0, 18, 1, 12, 7, 6], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 6], ![0, 18, 19, 1, 11, 10], ![0, 18, 19, 1, 12, 10], ![0, 18, 19, 20, 1, 12], ![0, 18, 19, 20, 16, 12], ![0, 18, 19, 17, 12, 10], ![0, 18, 19, 17, 16, 12], ![0, 18, 19, 3, 6, 10], ![0, 18, 19, 3, 11, 10], ![0, 18, 19, 17, 6, 10], ![0, 18, 15, 12, 6, 10], ![0, 18, 15, 12, 7, 6], ![0, 18, 15, 17, 12, 10], ![0, 18, 15, 17, 16, 12], ![0, 18, 15, 17, 6, 10], ![0, 21, 14, 15, 16, 12], ![0, 21, 18, 15, 16, 12], ![0, 21, 18, 20, 1, 12], ![0, 21, 18, 20, 16, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 11304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨0, 4116⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 255⟩, ⟨195, 0⟩], ⟨0, 132168⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 14916⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10392⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨120, 0⟩, ⟨0, 195⟩, ⟨0, 416⟩, ⟨289, 0⟩, ⟨0, 221⟩], ⟨0, 263880⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8472⟩⟩, [9, 12], [10, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨3288, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨51624, 0⟩⟩, [15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36120, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37032⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [16, 17], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 47⟩], ⟨0, 65316⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨242, 0⟩], ⟨182160, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨56736, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [21, 22, 23, 24, 25, 26, 36, 37], [27, 28, 29, 30, 31, 32, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [21, 22, 23, 24, 25, 26], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 18720⟩⟩, [21, 22, 23, 24, 25, 26], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨240, 0⟩, ⟨136, 0⟩, ⟨136, 0⟩, ⟨136, 0⟩], ⟨371880, 0⟩⟩, [23, 36], [24, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨37440, 0⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨4824, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 29364⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49164⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [27, 28, 29, 43], [30, 31, 32, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [27, 28, 29, 30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨28620, 0⟩⟩, [27, 28, 29, 30, 31, 32], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨28872, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 9072⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨16, 0⟩], ⟨9648, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 480⟩, ⟨0, 47⟩, ⟨0, 497⟩, ⟨0, 272⟩], ⟨0, 743760⟩⟩, [36, 37], [40]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 240⟩, ⟨0, 136⟩, ⟨0, 136⟩, ⟨0, 136⟩], ⟨0, 385560⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨480, 0⟩, ⟨497, 0⟩, ⟨47, 0⟩, ⟨272, 0⟩], ⟨771120, 0⟩⟩, [38, 39], [40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [41], [42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [42], [43, 44]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 8, 9, 9, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [8, 8, 9, 9, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [11, 7, 7, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [7, 7, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [12, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [13, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6], [13, 15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [20, 20, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [21, 22, 22, 23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [22, 22, 23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [24, 25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19], [26, 27, 27, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [27, 27, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [33, 34, 34, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [34, 34, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [35, 29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [29, 29, 29, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32], [36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [38, 41, 41, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [41, 41, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [42, 39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [39, 39, 39, 40, 40, 40, 40, 40, 32, 32, 32, 32], [43, 44, 45, 45, 45, 45, 45, 32, 32, 32, 32], [44, 45, 45, 45, 45, 45, 32, 32, 32, 32], [45, 45, 45, 45, 45, 32, 32, 32, 32], [33, 29, 29, 46, 32, 32, 32, 32], [29, 29, 46, 32, 32, 32, 32], [47, 48, 32, 32, 32, 32], [48, 32, 32, 32, 32], [32, 32, 32, 32], [49, 49, 49], [50, 50], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0369 w150MassD6Chunk0369_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0370 w150MassD6Chunk0370_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0371 w150MassD6Chunk0371_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0372 w150MassD6Chunk0372_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0373 w150MassD6Chunk0373_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0374 w150MassD6Chunk0374_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0375 w150MassD6Chunk0375_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0376 w150MassD6Chunk0376_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237325953305514159775422439291415920219730739200⟩

theorem w150D6Packet0248_misc : w150D6Packet0248Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0248_vertices01 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices02 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices03 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices04 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices05 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices06 : sliceAll w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0248_vertices_all : sliceLedger w150D6Packet0248Packet.geometry.vertices (fastVertexTest w150D6Packet0248Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_vertices01, w150D6Packet0248_vertices02, w150D6Packet0248_vertices03, w150D6Packet0248_vertices04, w150D6Packet0248_vertices05, w150D6Packet0248_vertices06] <;> decide

theorem w150D6Packet0248_vertices_all_standard : sliceLedger w150D6Packet0248Packet.geometry.vertices (w150D6Packet0248Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0248_vertices_all

theorem w150D6Packet0248_planes01 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes02 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes03 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes04 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes05 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes06 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes07 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes08 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes09 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes10 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes11 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes12 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes13 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes14 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes15 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes16 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes17 : sliceAll w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0248_planes_all : sliceLedger w150D6Packet0248Packet.geometry.planes (fun G => G.check w150D6Packet0248Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_planes01, w150D6Packet0248_planes02, w150D6Packet0248_planes03, w150D6Packet0248_planes04, w150D6Packet0248_planes05, w150D6Packet0248_planes06, w150D6Packet0248_planes07, w150D6Packet0248_planes08, w150D6Packet0248_planes09, w150D6Packet0248_planes10, w150D6Packet0248_planes11, w150D6Packet0248_planes12, w150D6Packet0248_planes13, w150D6Packet0248_planes14, w150D6Packet0248_planes15, w150D6Packet0248_planes16, w150D6Packet0248_planes17] <;> decide

theorem w150D6Packet0248_pairs01 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs02 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs03 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs04 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs05 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs06 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs07 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs08 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs09 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs10 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs11 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs12 : sliceAll (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0248_pairs_all : sliceLedger (List.range w150D6Packet0248Packet.geometry.faces.length) w150D6Packet0248Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_pairs01, w150D6Packet0248_pairs02, w150D6Packet0248_pairs03, w150D6Packet0248_pairs04, w150D6Packet0248_pairs05, w150D6Packet0248_pairs06, w150D6Packet0248_pairs07, w150D6Packet0248_pairs08, w150D6Packet0248_pairs09, w150D6Packet0248_pairs10, w150D6Packet0248_pairs11, w150D6Packet0248_pairs12] <;> decide

theorem w150D6Packet0248_volumes01 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes02 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes03 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes04 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes05 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes06 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes07 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes08 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes09 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes10 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes11 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes12 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes13 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes14 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes15 : sliceAll (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0248_volumes_all : sliceLedger (List.finRange w150D6Packet0248Packet.masses.length) (w150D6Packet0248Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0248_volumes01, w150D6Packet0248_volumes02, w150D6Packet0248_volumes03, w150D6Packet0248_volumes04, w150D6Packet0248_volumes05, w150D6Packet0248_volumes06, w150D6Packet0248_volumes07, w150D6Packet0248_volumes08, w150D6Packet0248_volumes09, w150D6Packet0248_volumes10, w150D6Packet0248_volumes11, w150D6Packet0248_volumes12, w150D6Packet0248_volumes13, w150D6Packet0248_volumes14, w150D6Packet0248_volumes15] <;> decide

def w150D6Packet0248 : List (ChamberPacket 5) := [w150D6Packet0248Packet]

theorem w150D6Packet0248_checked : w150D6Packet0248.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0248_misc w150D6Packet0248_vertices_all_standard w150D6Packet0248_planes_all w150D6Packet0248_pairs_all w150D6Packet0248_volumes_all, rfl⟩

theorem w150D6Packet0248_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0248) 32651735040000000000000 432655084800 = true := by decide +kernel


end Goldbach.DS7.Finite
