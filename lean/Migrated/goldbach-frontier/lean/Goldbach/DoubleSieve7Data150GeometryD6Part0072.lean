import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part015
import Goldbach.DoubleSieve7Data150MassD6Part016
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0072Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14150, 15068, 15509, 16726, 17762, 21585], 28⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 8, 4], ![0, 1, 9, 2, 3, 5], ![0, 1, 9, 2, 7, 3], ![0, 1, 9, 10, 2, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 11, 4, 5], ![0, 1, 9, 11, 10, 5], ![0, 2, 12, 3, 4, 5], ![0, 2, 12, 13, 14, 15], ![0, 2, 12, 14, 4, 5], ![0, 2, 12, 14, 15, 4], ![0, 2, 12, 14, 16, 5], ![0, 2, 17, 6, 3, 4], ![0, 2, 17, 6, 7, 3], ![0, 2, 17, 6, 8, 4], ![0, 2, 17, 12, 3, 4], ![0, 2, 17, 12, 13, 15], ![0, 2, 17, 12, 15, 4], ![0, 2, 17, 18, 7, 3], ![0, 2, 17, 18, 12, 3], ![0, 2, 17, 15, 8, 4], ![0, 19, 9, 2, 3, 5], ![0, 19, 9, 2, 7, 3], ![0, 19, 9, 10, 2, 5], ![0, 19, 2, 12, 3, 5], ![0, 19, 2, 12, 16, 5], ![0, 19, 2, 18, 7, 3], ![0, 19, 2, 18, 12, 3], ![0, 19, 20, 10, 2, 5], ![0, 19, 20, 2, 16, 5], ![0, 19, 9, 3, 4, 5], ![0, 19, 9, 11, 4, 5], ![0, 19, 9, 11, 10, 5], ![0, 19, 12, 3, 4, 5], ![0, 19, 12, 13, 14, 15], ![0, 19, 12, 14, 4, 5], ![0, 19, 12, 14, 15, 4], ![0, 19, 12, 14, 16, 5], ![0, 19, 21, 11, 4, 5], ![0, 19, 21, 11, 10, 5], ![0, 19, 21, 14, 4, 5], ![0, 19, 21, 14, 15, 4], ![0, 19, 21, 14, 16, 5], ![0, 19, 21, 20, 10, 5], ![0, 19, 21, 20, 16, 5], ![0, 19, 21, 22, 14, 15], ![0, 19, 22, 13, 14, 15]], [
      ⟨⟨![⟨29, 0⟩, ⟨38, 0⟩, ⟨54, 0⟩, ⟨46, 0⟩, ⟨29, 0⟩], ⟨110472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4512⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 38⟩, ⟨0, 54⟩, ⟨0, 42⟩, ⟨0, 29⟩], ⟨0, 106008⟩⟩, [0, 1, 2, 3], [7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17], [21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 8220⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2232, 0⟩⟩, [1, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1, 15], [3, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [2, 16], [3, 17]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨29, 0⟩], ⟨90096, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 90096⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 26⟩, ⟨0, 29⟩], ⟨0, 81168⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 473⟩, ⟨0, 538⟩, ⟨0, 618⟩, ⟨0, 558⟩, ⟨0, 493⟩], ⟨0, 1509312⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [8, 34, 41], [9, 35, 42]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2256, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1626, 0⟩⟩, [10], [12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩], ⟨26172, 0⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 27702⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨151, 0⟩, ⟨151, 0⟩, ⟨255, 0⟩, ⟨34, 0⟩], ⟨354870, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 13194⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 36432⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨44640, 0⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [15, 16, 17, 31, 41, 42, 46], [23, 32, 43, 44, 45, 47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨10602, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 16⟩, ⟨239, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨86490, 0⟩⟩, [18], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨2232, 0⟩⟩, [18, 19, 20], [21, 22]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32922⟩⟩, [18, 19, 20], [23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 40⟩, ⟨0, 85⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 63054⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [21, 29], [22, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1674⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨21612, 0⟩⟩, [24, 27, 28], [25, 29, 30]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21612⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨28308, 0⟩⟩, [24, 25, 26], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [24, 25, 26], [31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 11568⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 26076⟩⟩, [27, 28, 29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 36⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 309372⟩⟩, [33], [34, 35]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨185, 0⟩, ⟨84, 0⟩, ⟨237, 0⟩, ⟨68, 0⟩], ⟨336156, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 16⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 298212⟩⟩, [33, 34, 35], [41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 12684⟩⟩, [33, 34, 35, 36], [37, 49]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨36, 0⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 269196⟩⟩, [36], [38, 39, 40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 68⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 327228⟩⟩, [36, 37, 38, 39, 40], [41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 221⟩, ⟨0, 68⟩, ⟨0, 289⟩, ⟨0, 84⟩], ⟨0, 386892⟩⟩, [36, 37, 38, 39, 40], [49]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨49, 0⟩, ⟨0, 68⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨60588, 0⟩⟩, [37], [38, 39, 40]⟩,
      ⟨⟨![⟨272, 0⟩, ⟨0, 1665⟩, ⟨324, 0⟩, ⟨0, 1717⟩, ⟨0, 612⟩], ⟨0, 1958508⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨153, 0⟩, ⟨36, 0⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨176652, 0⟩⟩, [38], [40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨117, 0⟩, ⟨0, 0⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨136476, 0⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 1674⟩⟩, [41, 42], [46, 47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨20646, 0⟩⟩, [41, 42], [48]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨33330, 0⟩⟩, [41, 42, 43, 44, 45, 46, 47, 48], [49]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨9486, 0⟩⟩, [43], [44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [43], [45]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [43, 44, 45], [46, 47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨18414, 0⟩⟩, [43, 44, 45], [48]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨81, 0⟩, ⟨0, 153⟩, ⟨0, 104⟩, ⟨0, 0⟩], ⟨0, 156240⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨16182, 0⟩⟩, [46, 47], [48]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 19, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [6, 7, 23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [8, 23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [25, 26, 27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [29, 27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [30, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [32, 33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [37, 32, 32, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [32, 32, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [30, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [24, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [39, 39, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [13, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [42, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 45], [46, 46, 46, 44, 44, 44, 44, 44, 44, 44, 44, 45], [47, 48, 44, 44, 44, 44, 44, 44, 44, 44, 45], [49, 44, 44, 44, 44, 44, 44, 44, 44, 45], [44, 44, 44, 44, 44, 44, 44, 44, 45], [13, 24, 24, 24, 50, 50, 51, 52], [24, 24, 24, 50, 50, 51, 52], [53, 54, 55, 55, 56, 52], [57, 55, 55, 56, 52], [55, 55, 56, 52], [24, 58, 52], [58, 52], [52], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960748884194963142745006120425958812073964077056⟩

theorem w150D6Packet0072_misc : w150D6Packet0072Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0072_vertices01 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices02 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices03 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices04 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices05 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices06 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 20 3 = true := by
  decide +kernel

theorem w150D6Packet0072_vertices_all : sliceLedger w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_vertices01, w150D6Packet0072_vertices02, w150D6Packet0072_vertices03, w150D6Packet0072_vertices04, w150D6Packet0072_vertices05, w150D6Packet0072_vertices06] <;> decide

theorem w150D6Packet0072_vertices_all_standard : sliceLedger w150D6Packet0072Packet.geometry.vertices (w150D6Packet0072Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0072_vertices_all

theorem w150D6Packet0072_planes01 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes02 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes03 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes04 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes05 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes06 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes07 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes08 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes09 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes10 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes11 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes12 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes13 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes14 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes15 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes16 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes17 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes18 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 51 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes19 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 54 3 = true := by
  decide +kernel

theorem w150D6Packet0072_planes20 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 57 2 = true := by
  decide +kernel

theorem w150D6Packet0072_planes_all : sliceLedger w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_planes01, w150D6Packet0072_planes02, w150D6Packet0072_planes03, w150D6Packet0072_planes04, w150D6Packet0072_planes05, w150D6Packet0072_planes06, w150D6Packet0072_planes07, w150D6Packet0072_planes08, w150D6Packet0072_planes09, w150D6Packet0072_planes10, w150D6Packet0072_planes11, w150D6Packet0072_planes12, w150D6Packet0072_planes13, w150D6Packet0072_planes14, w150D6Packet0072_planes15, w150D6Packet0072_planes16, w150D6Packet0072_planes17, w150D6Packet0072_planes18, w150D6Packet0072_planes19, w150D6Packet0072_planes20] <;> decide

theorem w150D6Packet0072_pairs01 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs02 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs03 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs04 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs05 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs06 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs07 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs08 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs09 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs10 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs11 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs12 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs13 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0072_pairs_all : sliceLedger (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_pairs01, w150D6Packet0072_pairs02, w150D6Packet0072_pairs03, w150D6Packet0072_pairs04, w150D6Packet0072_pairs05, w150D6Packet0072_pairs06, w150D6Packet0072_pairs07, w150D6Packet0072_pairs08, w150D6Packet0072_pairs09, w150D6Packet0072_pairs10, w150D6Packet0072_pairs11, w150D6Packet0072_pairs12, w150D6Packet0072_pairs13] <;> decide

theorem w150D6Packet0072_volumes01 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes02 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes03 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes04 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes05 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes06 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes07 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes08 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes09 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes10 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes11 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes12 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes13 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes14 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes15 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes16 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes17 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0072_volumes_all : sliceLedger (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_volumes01, w150D6Packet0072_volumes02, w150D6Packet0072_volumes03, w150D6Packet0072_volumes04, w150D6Packet0072_volumes05, w150D6Packet0072_volumes06, w150D6Packet0072_volumes07, w150D6Packet0072_volumes08, w150D6Packet0072_volumes09, w150D6Packet0072_volumes10, w150D6Packet0072_volumes11, w150D6Packet0072_volumes12, w150D6Packet0072_volumes13, w150D6Packet0072_volumes14, w150D6Packet0072_volumes15, w150D6Packet0072_volumes16, w150D6Packet0072_volumes17] <;> decide

def w150D6Packet0072 : List (ChamberPacket 5) := [w150D6Packet0072Packet]

theorem w150D6Packet0072_checked : w150D6Packet0072.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0072_misc w150D6Packet0072_vertices_all_standard w150D6Packet0072_planes_all w150D6Packet0072_pairs_all w150D6Packet0072_volumes_all, rfl⟩

theorem w150D6Packet0072_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0072) 32651735040000000000000 1767655473480 = true := by decide +kernel


end Goldbach.DS7.Finite
