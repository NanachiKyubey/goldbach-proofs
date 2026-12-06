import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part103
import Goldbach.DoubleSieve7Data150MassD6Part104
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0347Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10190, 10294, 12178, 12282, 13472, 13584], 20⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 7, 8, 10], ![0, 1, 3, 7, 10, 6], ![0, 1, 3, 9, 11, 12], ![0, 1, 3, 9, 12, 10], ![0, 1, 3, 4, 11, 12], ![0, 1, 3, 4, 12, 5], ![0, 1, 3, 12, 10, 6], ![0, 1, 3, 12, 5, 6], ![0, 13, 3, 9, 11, 12], ![0, 13, 3, 9, 12, 10], ![0, 13, 3, 4, 11, 12], ![0, 13, 3, 4, 12, 5], ![0, 13, 3, 12, 10, 6], ![0, 13, 3, 12, 5, 6], ![0, 13, 14, 12, 10, 6], ![0, 13, 14, 12, 5, 6], ![0, 13, 14, 15, 10, 6], ![0, 13, 16, 4, 11, 12], ![0, 13, 16, 4, 12, 5], ![0, 13, 16, 14, 12, 5], ![0, 13, 3, 8, 9, 10], ![0, 13, 3, 7, 8, 10], ![0, 13, 3, 7, 10, 6], ![0, 13, 17, 8, 9, 10], ![0, 13, 18, 17, 8, 10], ![0, 13, 18, 7, 8, 10], ![0, 13, 18, 7, 10, 6], ![0, 13, 18, 15, 10, 6], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 5, 6], ![0, 19, 2, 3, 7, 6], ![0, 19, 13, 3, 7, 6], ![0, 19, 13, 18, 7, 6], ![0, 19, 13, 18, 15, 6], ![0, 19, 13, 3, 4, 5], ![0, 19, 13, 3, 5, 6], ![0, 19, 13, 16, 4, 5], ![0, 19, 13, 16, 14, 5], ![0, 19, 13, 14, 5, 6], ![0, 19, 13, 14, 15, 6]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 1⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 26784⟩⟩, [0, 8, 9, 32], [1, 10, 11, 33]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 66384⟩⟩, [0, 1, 32, 33], [2, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨50, 0⟩], ⟨36048, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4268, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 81960⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [3, 6, 7, 8, 12, 13, 14, 21, 24, 27], [4, 5, 9, 10, 11, 15, 16, 17, 22, 25, 26, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩], ⟨137036, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 51⟩], ⟨16104, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 56036⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 46⟩], ⟨0, 29980⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 27512⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 53788⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31104⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1132, 0⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22], [18, 19, 20, 23]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨51696, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 134788⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 1⟩, ⟨0, 23⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 25660⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 44⟩], ⟨0, 28636⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 105948⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 90⟩, ⟨43, 0⟩, ⟨0, 47⟩], ⟨0, 86112⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50188⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 94⟩, ⟨0, 141⟩, ⟨8, 0⟩, ⟨0, 94⟩], ⟨0, 216372⟩⟩, [24, 25, 26], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 47⟩], ⟨18792, 0⟩⟩, [25, 28, 29], [26, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 94⟩], ⟨0, 65808⟩⟩, [28], [29, 30]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨137, 0⟩, ⟨47, 0⟩], ⟨187992, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 14256⟩⟩, [32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [32, 33, 34], [38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 45⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 45252⟩⟩, [35], [36, 37]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨126252, 0⟩⟩, [35, 36, 37], [38, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [36, 38, 39, 40], [37, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 1⟩, ⟨0, 45⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨0, 47052⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨137, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩], ⟨295452, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [40, 41], [42, 43]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨105948, 0⟩⟩, [42], [43]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 14, 7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [14, 14, 7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 19, 19, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 23, 23, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 15, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [7, 7, 7, 7, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [28, 28, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 29, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [29, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [0, 1, 30, 30, 30, 31, 31, 31, 31, 31, 31], [1, 30, 30, 30, 31, 31, 31, 31, 31, 31], [30, 30, 30, 31, 31, 31, 31, 31, 31], [32, 32, 33, 33, 33, 33, 33, 33], [34, 33, 33, 33, 33, 33, 33], [33, 33, 33, 33, 33, 33], [35, 36, 36, 34, 34], [36, 36, 34, 34], [34, 37, 37], [37, 37], [38], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0616 w150MassD6Chunk0616_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0617 w150MassD6Chunk0617_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0618 w150MassD6Chunk0618_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316740169206639469655985773209968487464823685120⟩

theorem w150D6Packet0347_misc : w150D6Packet0347Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0347_vertices01 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0347_vertices02 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0347_vertices03 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0347_vertices04 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0347_vertices05 : sliceAll w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0347_vertices_all : sliceLedger w150D6Packet0347Packet.geometry.vertices (fastVertexTest w150D6Packet0347Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_vertices01, w150D6Packet0347_vertices02, w150D6Packet0347_vertices03, w150D6Packet0347_vertices04, w150D6Packet0347_vertices05] <;> decide

theorem w150D6Packet0347_vertices_all_standard : sliceLedger w150D6Packet0347Packet.geometry.vertices (w150D6Packet0347Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0347_vertices_all

theorem w150D6Packet0347_planes01 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes02 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes03 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes04 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes05 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes06 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes07 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes08 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes09 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes10 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes11 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes12 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes13 : sliceAll w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0347_planes_all : sliceLedger w150D6Packet0347Packet.geometry.planes (fun G => G.check w150D6Packet0347Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_planes01, w150D6Packet0347_planes02, w150D6Packet0347_planes03, w150D6Packet0347_planes04, w150D6Packet0347_planes05, w150D6Packet0347_planes06, w150D6Packet0347_planes07, w150D6Packet0347_planes08, w150D6Packet0347_planes09, w150D6Packet0347_planes10, w150D6Packet0347_planes11, w150D6Packet0347_planes12, w150D6Packet0347_planes13] <;> decide

theorem w150D6Packet0347_pairs01 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs02 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs03 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs04 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs05 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs06 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs07 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs08 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs09 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs10 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs11 : sliceAll (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0347_pairs_all : sliceLedger (List.range w150D6Packet0347Packet.geometry.faces.length) w150D6Packet0347Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_pairs01, w150D6Packet0347_pairs02, w150D6Packet0347_pairs03, w150D6Packet0347_pairs04, w150D6Packet0347_pairs05, w150D6Packet0347_pairs06, w150D6Packet0347_pairs07, w150D6Packet0347_pairs08, w150D6Packet0347_pairs09, w150D6Packet0347_pairs10, w150D6Packet0347_pairs11] <;> decide

theorem w150D6Packet0347_volumes01 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes02 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes03 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes04 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes05 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes06 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes07 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes08 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes09 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes10 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes11 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes12 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes13 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes14 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes15 : sliceAll (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 2 = true := by
  decide +kernel

theorem w150D6Packet0347_volumes_all : sliceLedger (List.finRange w150D6Packet0347Packet.masses.length) (w150D6Packet0347Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0347_volumes01, w150D6Packet0347_volumes02, w150D6Packet0347_volumes03, w150D6Packet0347_volumes04, w150D6Packet0347_volumes05, w150D6Packet0347_volumes06, w150D6Packet0347_volumes07, w150D6Packet0347_volumes08, w150D6Packet0347_volumes09, w150D6Packet0347_volumes10, w150D6Packet0347_volumes11, w150D6Packet0347_volumes12, w150D6Packet0347_volumes13, w150D6Packet0347_volumes14, w150D6Packet0347_volumes15] <;> decide

def w150D6Packet0347 : List (ChamberPacket 5) := [w150D6Packet0347Packet]

theorem w150D6Packet0347_checked : w150D6Packet0347.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0347_misc w150D6Packet0347_vertices_all_standard w150D6Packet0347_planes_all w150D6Packet0347_pairs_all w150D6Packet0347_volumes_all, rfl⟩

theorem w150D6Packet0347_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0347) 32651735040000000000000 2967552000 = true := by decide +kernel


end Goldbach.DS7.Finite
