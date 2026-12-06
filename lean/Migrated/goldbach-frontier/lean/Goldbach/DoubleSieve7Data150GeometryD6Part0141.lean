import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part034
import Goldbach.DoubleSieve7Data150MassD6Part035
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0141Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11106, 11711, 11978, 14196, 14875, 18934], 23⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 5], ![0, 1, 2, 8, 4, 5], ![0, 1, 2, 8, 7, 5], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 4, 10], ![0, 1, 3, 6, 4, 10], ![0, 1, 2, 6, 4, 10], ![0, 1, 2, 8, 4, 10], ![0, 1, 2, 8, 11, 10], ![0, 3, 12, 9, 4, 5], ![0, 3, 12, 9, 4, 10], ![0, 3, 12, 13, 9, 10], ![0, 3, 14, 15, 6, 4], ![0, 3, 14, 15, 12, 4], ![0, 3, 14, 15, 16, 6], ![0, 3, 14, 6, 4, 10], ![0, 3, 14, 12, 4, 10], ![0, 3, 14, 12, 13, 10], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 4], ![0, 17, 2, 7, 3, 5], ![0, 17, 2, 8, 4, 5], ![0, 17, 2, 8, 7, 5], ![0, 17, 3, 12, 4, 5], ![0, 17, 3, 15, 6, 4], ![0, 17, 3, 15, 12, 4], ![0, 17, 3, 15, 16, 6], ![0, 17, 2, 3, 16, 6], ![0, 17, 1, 8, 4, 5], ![0, 17, 1, 8, 7, 5], ![0, 17, 1, 9, 4, 5], ![0, 17, 1, 9, 4, 10], ![0, 17, 1, 8, 4, 10], ![0, 17, 1, 8, 11, 10], ![0, 17, 12, 9, 4, 5], ![0, 17, 12, 9, 4, 10], ![0, 17, 12, 13, 9, 10], ![0, 17, 18, 1, 9, 10], ![0, 17, 18, 1, 11, 10], ![0, 17, 18, 13, 9, 10], ![0, 17, 18, 19, 1, 11], ![0, 17, 18, 19, 20, 1], ![0, 17, 21, 18, 19, 20]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨451, 0⟩, ⟨35, 0⟩, ⟨0, 477⟩, ⟨0, 416⟩, ⟨0, 0⟩], ⟨0, 273108⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 14, 15, 16], [5, 6, 7, 17]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 221⟩, ⟨0, 221⟩, ⟨0, 416⟩, ⟨0, 544⟩], ⟨0, 880212⟩⟩, [0, 1, 2, 3, 4], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨29, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨52884, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨60180, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 429⟩, ⟨0, 13⟩, ⟨0, 416⟩, ⟨0, 464⟩], ⟨0, 790932⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨509, 0⟩, ⟨0, 67⟩, ⟨416, 0⟩, ⟨544, 0⟩], ⟨880212, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15324⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 8484⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨179, 0⟩, ⟨51, 0⟩, ⟨0, 493⟩, ⟨0, 416⟩, ⟨0, 544⟩], ⟨0, 756180⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨2485, 0⟩, ⟨0, 2907⟩, ⟨0, 7259⟩, ⟨0, 9568⟩, ⟨0, 7888⟩], ⟨0, 15084492⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 2139⟩, ⟨0, 2907⟩, ⟨0, 7259⟩, ⟨0, 9568⟩, ⟨0, 12512⟩], ⟨0, 20244876⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 51⟩, ⟨493, 0⟩, ⟨544, 0⟩, ⟨493, 0⟩], ⟨853056, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 51⟩, ⟨493, 0⟩, ⟨544, 0⟩, ⟨517, 0⟩], ⟨868896, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨64, 0⟩, ⟨13, 0⟩], ⟨80316, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 25758⟩⟩, [11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [11, 12, 13, 14, 15, 16, 17, 18, 19], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [14, 26], [15, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [14, 26], [16, 28]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨7572, 0⟩⟩, [14, 15, 16], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 16500⟩⟩, [15, 27], [16, 28]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨8484, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 120⟩, ⟨0, 255⟩, ⟨255, 0⟩, ⟨0, 0⟩, ⟨271, 0⟩], ⟨124140, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3026, 0⟩, ⟨3881, 0⟩, ⟨5401, 0⟩, ⟨11424, 0⟩, ⟨9809, 0⟩], ⟨19681920, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 178⟩, ⟨0, 178⟩, ⟨0, 368⟩, ⟨0, 672⟩, ⟨0, 577⟩], ⟨0, 1157760⟩⟩, [20, 21], [22]⟩,
      ⟨⟨![⟨0, 2646⟩, ⟨0, 3881⟩, ⟨0, 5401⟩, ⟨0, 11044⟩, ⟨0, 9809⟩], ⟨0, 19257840⟩⟩, [20, 21], [23, 24]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨89, 0⟩, ⟨184, 0⟩, ⟨336, 0⟩, ⟨336, 0⟩], ⟨610230, 0⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨178, 0⟩, ⟨273, 0⟩, ⟨273, 0⟩, ⟨672, 0⟩, ⟨577, 0⟩], ⟨1157760, 0⟩⟩, [20, 21, 22, 23, 24], [29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩], ⟨0, 24018⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 520⟩, ⟨0, 26⟩, ⟨0, 520⟩, ⟨0, 577⟩], ⟨0, 988128⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨260, 0⟩, ⟨13, 0⟩, ⟨336, 0⟩, ⟨13, 0⟩], ⟨397050, 0⟩⟩, [25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 89⟩, ⟨63, 0⟩, ⟨0, 336⟩, ⟨0, 336⟩, ⟨0, 488⟩], ⟨0, 710550⟩⟩, [25, 26, 27, 28], [29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨349, 0⟩, ⟨8, 0⟩, ⟨336, 0⟩, ⟨17, 0⟩], ⟨403842, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 349⟩, ⟨0, 8⟩, ⟨0, 336⟩, ⟨0, 0⟩], ⟨0, 392622⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 340⟩, ⟨0, 17⟩, ⟨0, 336⟩, ⟨0, 17⟩], ⟨0, 403842⟩⟩, [30, 31], [34, 35]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 249⟩, ⟨0, 3⟩, ⟨0, 236⟩, ⟨5, 0⟩], ⟨0, 272532⟩⟩, [30, 31, 32, 33, 34, 35], [36, 37, 38]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 693⟩, ⟨0, 21⟩, ⟨0, 672⟩, ⟨0, 5⟩], ⟨0, 788544⟩⟩, [30, 31, 32, 33, 34, 35], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 1259⟩, ⟨0, 43⟩, ⟨0, 1221⟩, ⟨0, 5⟩], ⟨0, 1430292⟩⟩, [30, 31, 32, 33, 34, 35], [44]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 6237⟩, ⟨0, 189⟩, ⟨0, 6048⟩, ⟨0, 85⟩], ⟨0, 7123296⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨156, 0⟩, ⟨4233, 0⟩, ⟨51, 0⟩, ⟨4032, 0⟩, ⟨0, 85⟩], ⟨4655364, 0⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨0, 299⟩, ⟨0, 7752⟩, ⟨0, 459⟩, ⟨0, 7728⟩, ⟨0, 391⟩], ⟨0, 9288366⟩⟩, [34], [35]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 300⟩, ⟨0, 15⟩, ⟨0, 298⟩, ⟨0, 15⟩], ⟨0, 358038⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 300⟩, ⟨0, 15⟩, ⟨0, 298⟩, ⟨0, 11⟩], ⟨0, 355398⟩⟩, [36, 37], [38]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 21⟩, ⟨0, 84⟩, ⟨0, 29⟩], ⟨0, 117036⟩⟩, [36, 37, 38], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 61⟩, ⟨0, 23⟩, ⟨0, 80⟩, ⟨0, 23⟩], ⟨0, 108612⟩⟩, [36, 37, 38], [44]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨0, 1785⟩, ⟨0, 1785⟩, ⟨0, 3360⟩, ⟨0, 2601⟩], ⟨0, 5642880⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨105, 0⟩, ⟨105, 0⟩, ⟨224, 0⟩, ⟨153, 0⟩], ⟨361344, 0⟩⟩, [39, 40], [41]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 672⟩, ⟨0, 5⟩], ⟨0, 788544⟩⟩, [39, 40], [42, 43]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨17, 0⟩], ⟨0, 14292⟩⟩, [39, 40, 41, 42, 43], [44]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 84⟩, ⟨0, 29⟩], ⟨0, 117036⟩⟩, [41], [42, 43]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 672⟩, ⟨289, 0⟩], ⟨0, 594504⟩⟩, [42], [43]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [15, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 3, 22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 3, 22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [3, 22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 27, 28, 28, 29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [27, 28, 28, 29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [32, 32, 29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [33, 29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [34, 34, 34, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [20, 21, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [23, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 41], [37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 41], [42, 43, 43, 39, 39, 39, 40, 40, 40, 40, 40, 41], [43, 43, 39, 39, 39, 40, 40, 40, 40, 40, 41], [44, 39, 39, 39, 40, 40, 40, 40, 40, 41], [39, 39, 39, 40, 40, 40, 40, 40, 41], [45, 46, 47, 47, 47, 47, 47, 48], [46, 47, 47, 47, 47, 47, 48], [47, 47, 47, 47, 47, 48], [49, 50, 51, 51, 52], [50, 51, 51, 52], [53, 53, 52], [54, 52], [52], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0201 w150MassD6Chunk0201_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0202 w150MassD6Chunk0202_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0202 w150MassD6Chunk0202_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0202 w150MassD6Chunk0202_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0202 w150MassD6Chunk0202_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0202 w150MassD6Chunk0202_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0203 w150MassD6Chunk0203_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0204 w150MassD6Chunk0204_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0205 w150MassD6Chunk0205_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0206 w150MassD6Chunk0206_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0206 w150MassD6Chunk0206_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0206 w150MassD6Chunk0206_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0206 w150MassD6Chunk0206_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0206 w150MassD6Chunk0206_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0207 w150MassD6Chunk0207_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0207 w150MassD6Chunk0207_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0207 w150MassD6Chunk0207_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0207 w150MassD6Chunk0207_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0207 w150MassD6Chunk0207_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163640542081240977939463792219159021275579279139416929053726260347273216⟩

theorem w150D6Packet0141_misc : w150D6Packet0141Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0141_vertices01 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices02 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices03 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices04 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices05 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices06 : sliceAll w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0141_vertices_all : sliceLedger w150D6Packet0141Packet.geometry.vertices (fastVertexTest w150D6Packet0141Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0141_vertices01, w150D6Packet0141_vertices02, w150D6Packet0141_vertices03, w150D6Packet0141_vertices04, w150D6Packet0141_vertices05, w150D6Packet0141_vertices06] <;> decide

theorem w150D6Packet0141_vertices_all_standard : sliceLedger w150D6Packet0141Packet.geometry.vertices (w150D6Packet0141Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0141_vertices_all

theorem w150D6Packet0141_planes01 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes02 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes03 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes04 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes05 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes06 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes07 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes08 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes09 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes10 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes11 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes12 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes13 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes14 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes15 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes16 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes17 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes18 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 51 3 = true := by
  decide +kernel

theorem w150D6Packet0141_planes19 : sliceAll w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 54 1 = true := by
  decide +kernel

theorem w150D6Packet0141_planes_all : sliceLedger w150D6Packet0141Packet.geometry.planes (fun G => G.check w150D6Packet0141Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0141_planes01, w150D6Packet0141_planes02, w150D6Packet0141_planes03, w150D6Packet0141_planes04, w150D6Packet0141_planes05, w150D6Packet0141_planes06, w150D6Packet0141_planes07, w150D6Packet0141_planes08, w150D6Packet0141_planes09, w150D6Packet0141_planes10, w150D6Packet0141_planes11, w150D6Packet0141_planes12, w150D6Packet0141_planes13, w150D6Packet0141_planes14, w150D6Packet0141_planes15, w150D6Packet0141_planes16, w150D6Packet0141_planes17, w150D6Packet0141_planes18, w150D6Packet0141_planes19] <;> decide

theorem w150D6Packet0141_pairs01 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs02 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs03 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs04 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs05 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs06 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs07 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs08 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs09 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs10 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs11 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs12 : sliceAll (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0141_pairs_all : sliceLedger (List.range w150D6Packet0141Packet.geometry.faces.length) w150D6Packet0141Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0141_pairs01, w150D6Packet0141_pairs02, w150D6Packet0141_pairs03, w150D6Packet0141_pairs04, w150D6Packet0141_pairs05, w150D6Packet0141_pairs06, w150D6Packet0141_pairs07, w150D6Packet0141_pairs08, w150D6Packet0141_pairs09, w150D6Packet0141_pairs10, w150D6Packet0141_pairs11, w150D6Packet0141_pairs12] <;> decide

theorem w150D6Packet0141_volumes01 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes02 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes03 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes04 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes05 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes06 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes07 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes08 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes09 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes10 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes11 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes12 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes13 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes14 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes15 : sliceAll (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0141_volumes_all : sliceLedger (List.finRange w150D6Packet0141Packet.masses.length) (w150D6Packet0141Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0141_volumes01, w150D6Packet0141_volumes02, w150D6Packet0141_volumes03, w150D6Packet0141_volumes04, w150D6Packet0141_volumes05, w150D6Packet0141_volumes06, w150D6Packet0141_volumes07, w150D6Packet0141_volumes08, w150D6Packet0141_volumes09, w150D6Packet0141_volumes10, w150D6Packet0141_volumes11, w150D6Packet0141_volumes12, w150D6Packet0141_volumes13, w150D6Packet0141_volumes14, w150D6Packet0141_volumes15] <;> decide

def w150D6Packet0141 : List (ChamberPacket 5) := [w150D6Packet0141Packet]

theorem w150D6Packet0141_checked : w150D6Packet0141.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0141_misc w150D6Packet0141_vertices_all_standard w150D6Packet0141_planes_all w150D6Packet0141_pairs_all w150D6Packet0141_volumes_all, rfl⟩

theorem w150D6Packet0141_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0141) 32651735040000000000000 1485749871000 = true := by decide +kernel


end Goldbach.DS7.Finite
