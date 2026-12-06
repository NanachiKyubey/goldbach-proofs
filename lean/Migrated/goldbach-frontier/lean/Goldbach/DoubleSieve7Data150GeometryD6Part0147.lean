import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part036
import Goldbach.DoubleSieve7Data150MassD6Part037
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0147Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11790, 12005, 12275, 15162, 15430, 19738], 24⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 3, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 10, 13, 14, 12], ![0, 9, 15, 3, 4, 5], ![0, 9, 15, 13, 3, 5], ![0, 9, 15, 13, 12, 5], ![0, 9, 15, 13, 14, 12], ![0, 9, 15, 16, 14, 12], ![0, 17, 6, 3, 4, 5], ![0, 17, 6, 7, 4, 5], ![0, 17, 6, 7, 8, 5], ![0, 17, 15, 3, 4, 5], ![0, 17, 15, 13, 3, 5], ![0, 17, 15, 13, 12, 5], ![0, 17, 15, 13, 14, 12], ![0, 17, 15, 16, 14, 12], ![0, 17, 18, 6, 7, 8], ![0, 17, 18, 16, 14, 12], ![0, 17, 18, 19, 6, 8], ![0, 17, 18, 19, 14, 12], ![0, 17, 18, 19, 8, 12], ![0, 17, 18, 19, 6, 7], ![0, 17, 18, 19, 20, 7], ![0, 17, 18, 19, 20, 21], ![0, 17, 19, 6, 3, 5], ![0, 17, 19, 6, 8, 5], ![0, 17, 19, 13, 3, 5], ![0, 17, 19, 13, 12, 5], ![0, 17, 19, 13, 14, 12], ![0, 17, 19, 8, 12, 5], ![0, 19, 1, 2, 3, 5], ![0, 19, 1, 6, 3, 5], ![0, 19, 1, 6, 8, 5], ![0, 19, 10, 2, 3, 5], ![0, 19, 10, 11, 2, 5], ![0, 19, 10, 11, 12, 5], ![0, 19, 10, 13, 3, 5], ![0, 19, 10, 13, 12, 5], ![0, 19, 10, 13, 14, 12], ![0, 19, 1, 11, 2, 5], ![0, 19, 1, 11, 12, 5], ![0, 19, 1, 8, 12, 5]], [
      ⟨⟨![⟨0, 507⟩, ⟨37, 0⟩, ⟨0, 427⟩, ⟨0, 1008⟩, ⟨0, 464⟩], ⟨0, 1384140⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨43, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩], ⟨78540, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨60180, 0⟩⟩, [0, 1, 2, 3, 16, 17, 18, 24], [26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 507⟩, ⟨37, 0⟩, ⟨0, 427⟩, ⟨0, 736⟩, ⟨0, 736⟩], ⟨0, 1384140⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 6, 39, 42, 47], [3, 7, 40, 43, 48]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 22440⟩⟩, [4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨15180, 0⟩⟩, [4], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 74460⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [5, 41], [6, 7, 42, 43]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [5, 41], [8, 9, 10, 44, 45, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨16500, 0⟩⟩, [6, 7, 42, 43], [8, 9, 10, 44, 45, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨5280, 0⟩⟩, [8, 12, 20, 34, 44], [9, 13, 21, 35, 45]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [8, 12, 20, 34, 44], [10, 14, 22, 36, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨16500, 0⟩⟩, [9, 13, 21, 35, 45], [10, 14, 22, 36, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩], ⟨5280, 0⟩⟩, [11, 19], [12, 13, 14, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨15180, 0⟩⟩, [11, 19], [15, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [12, 13, 14, 20, 21, 22], [15, 23]⟩,
      ⟨⟨![⟨0, 899⟩, ⟨29, 0⟩, ⟨0, 435⟩, ⟨0, 1120⟩, ⟨0, 736⟩], ⟨0, 1825260⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨48, 0⟩, ⟨16, 0⟩], ⟨62940, 0⟩⟩, [16, 17, 18], [19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [16, 17, 18], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨2, 0⟩], ⟨69240, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 75⟩, ⟨41, 0⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 55⟩, ⟨0, 17⟩], ⟨0, 70980⟩⟩, [19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨48, 0⟩, ⟨32, 0⟩], ⟨70740, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [24], [29, 30, 31]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 17⟩, ⟨21, 0⟩, ⟨59, 0⟩, ⟨2, 0⟩], ⟨69240, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 32⟩], ⟨0, 72720⟩⟩, [25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [25], [29, 30, 31]⟩,
      ⟨⟨![⟨273, 0⟩, ⟨273, 0⟩, ⟨273, 0⟩, ⟨767, 0⟩, ⟨672, 0⟩], ⟨1326480, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨273, 0⟩, ⟨273, 0⟩, ⟨273, 0⟩, ⟨767, 0⟩, ⟨577, 0⟩], ⟨1263780, 0⟩⟩, [26, 32, 33, 38, 39, 40], [28, 37, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 2⟩], ⟨0, 69240⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨0, 273⟩, ⟨0, 273⟩, ⟨0, 767⟩, ⟨0, 976⟩], ⟨0, 1527120⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 1003⟩, ⟨0, 5⟩], ⟨0, 1157940⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 651⟩, ⟨0, 651⟩, ⟨0, 651⟩, ⟨0, 1829⟩, ⟨0, 5⟩], ⟨0, 2108820⟩⟩, [29], [31]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨17, 0⟩], ⟨0, 56700⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 719⟩, ⟨383, 0⟩, ⟨0, 168⟩, ⟨0, 472⟩, ⟨0, 16⟩], ⟨0, 553920⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨284, 0⟩, ⟨94, 0⟩, ⟨189, 0⟩, ⟨531, 0⟩, ⟨341, 0⟩], ⟨836340, 0⟩⟩, [32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 756⟩, ⟨42, 0⟩, ⟨0, 357⟩, ⟨0, 1003⟩, ⟨0, 509⟩], ⟨0, 1490580⟩⟩, [34, 35, 36], [37]⟩,
      ⟨⟨![⟨0, 5876⟩, ⟨0, 2646⟩, ⟨0, 5401⟩, ⟨0, 13039⟩, ⟨0, 9809⟩], ⟨0, 21484260⟩⟩, [38], [39, 40]⟩,
      ⟨⟨![⟨262, 0⟩, ⟨262, 0⟩, ⟨547, 0⟩, ⟨1003, 0⟩, ⟨1003, 0⟩], ⟨1816620, 0⟩⟩, [38, 39, 40], [41, 42, 43, 44, 45, 46]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨70, 0⟩, ⟨0, 329⟩, ⟨0, 177⟩, ⟨0, 481⟩], ⟨0, 521220⟩⟩, [41, 42, 43, 44, 45, 46], [47, 48, 49]⟩,
      ⟨⟨![⟨0, 12012⟩, ⟨1554, 0⟩, ⟨0, 10017⟩, ⟨0, 19175⟩, ⟨0, 14425⟩], ⟨0, 31594500⟩⟩, [47, 48], [49]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 13, 13, 13, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 13, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 15, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 17, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 15, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [17, 17, 17, 18, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [14, 15, 19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [16, 19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 3, 3, 3, 28, 28, 28, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [30, 30, 30, 31, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [32, 33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [35, 34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [36, 37, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [38, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [39, 40, 40, 40, 33, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [40, 40, 40, 33, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [14, 15, 41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [16, 41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [42, 42, 43, 43, 43, 43, 43, 43, 33, 33, 33], [5, 43, 43, 43, 43, 43, 43, 33, 33, 33], [43, 43, 43, 43, 43, 43, 33, 33, 33], [10, 10, 11, 11, 11, 44, 44, 44], [5, 13, 13, 13, 44, 44, 44], [13, 13, 13, 44, 44, 44], [14, 15, 44, 44, 44], [16, 44, 44, 44], [44, 44, 44], [5, 45], [45], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722005001921163640489425095143660870443260145179440363119691869228779170633191784448⟩

theorem w150D6Packet0147_misc : w150D6Packet0147Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0147_vertices01 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices02 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices03 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices04 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices05 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices06 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0147_vertices_all : sliceLedger w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_vertices01, w150D6Packet0147_vertices02, w150D6Packet0147_vertices03, w150D6Packet0147_vertices04, w150D6Packet0147_vertices05, w150D6Packet0147_vertices06] <;> decide

theorem w150D6Packet0147_vertices_all_standard : sliceLedger w150D6Packet0147Packet.geometry.vertices (w150D6Packet0147Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0147_vertices_all

theorem w150D6Packet0147_planes01 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes02 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes03 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes04 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes05 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes06 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes07 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes08 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes09 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes10 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes11 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes12 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes13 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes14 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes15 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0147_planes16 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 45 1 = true := by
  decide +kernel

theorem w150D6Packet0147_planes_all : sliceLedger w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_planes01, w150D6Packet0147_planes02, w150D6Packet0147_planes03, w150D6Packet0147_planes04, w150D6Packet0147_planes05, w150D6Packet0147_planes06, w150D6Packet0147_planes07, w150D6Packet0147_planes08, w150D6Packet0147_planes09, w150D6Packet0147_planes10, w150D6Packet0147_planes11, w150D6Packet0147_planes12, w150D6Packet0147_planes13, w150D6Packet0147_planes14, w150D6Packet0147_planes15, w150D6Packet0147_planes16] <;> decide

theorem w150D6Packet0147_pairs01 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs02 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs03 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs04 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs05 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs06 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs07 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs08 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs09 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs10 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs11 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs12 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs13 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0147_pairs_all : sliceLedger (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_pairs01, w150D6Packet0147_pairs02, w150D6Packet0147_pairs03, w150D6Packet0147_pairs04, w150D6Packet0147_pairs05, w150D6Packet0147_pairs06, w150D6Packet0147_pairs07, w150D6Packet0147_pairs08, w150D6Packet0147_pairs09, w150D6Packet0147_pairs10, w150D6Packet0147_pairs11, w150D6Packet0147_pairs12, w150D6Packet0147_pairs13] <;> decide

theorem w150D6Packet0147_volumes01 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes02 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes03 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes04 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes05 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes06 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes07 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes08 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes09 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes10 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes11 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes12 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes13 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes14 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes15 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes16 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes17 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0147_volumes_all : sliceLedger (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_volumes01, w150D6Packet0147_volumes02, w150D6Packet0147_volumes03, w150D6Packet0147_volumes04, w150D6Packet0147_volumes05, w150D6Packet0147_volumes06, w150D6Packet0147_volumes07, w150D6Packet0147_volumes08, w150D6Packet0147_volumes09, w150D6Packet0147_volumes10, w150D6Packet0147_volumes11, w150D6Packet0147_volumes12, w150D6Packet0147_volumes13, w150D6Packet0147_volumes14, w150D6Packet0147_volumes15, w150D6Packet0147_volumes16, w150D6Packet0147_volumes17] <;> decide

def w150D6Packet0147 : List (ChamberPacket 5) := [w150D6Packet0147Packet]

theorem w150D6Packet0147_checked : w150D6Packet0147.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0147_misc w150D6Packet0147_vertices_all_standard w150D6Packet0147_planes_all w150D6Packet0147_pairs_all w150D6Packet0147_volumes_all, rfl⟩

theorem w150D6Packet0147_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0147) 32651735040000000000000 508141026000 = true := by decide +kernel


end Goldbach.DS7.Finite
