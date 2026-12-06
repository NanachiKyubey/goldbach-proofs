import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part104
import Goldbach.DoubleSieve7Data150MassD6Part105
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0349Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11292, 11340, 13338, 13386, 14820, 15024], 22⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 3, 6, 8], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 6, 8], ![0, 1, 10, 2, 7, 8], ![0, 1, 10, 2, 9, 8], ![0, 1, 10, 7, 11, 12], ![0, 1, 10, 7, 8, 12], ![0, 1, 10, 13, 9, 8], ![0, 1, 10, 13, 8, 12], ![0, 1, 14, 10, 2, 9], ![0, 1, 14, 10, 13, 9], ![0, 1, 14, 2, 4, 5], ![0, 1, 14, 2, 9, 5], ![0, 15, 10, 2, 7, 8], ![0, 15, 10, 2, 9, 8], ![0, 15, 10, 7, 11, 12], ![0, 15, 10, 7, 8, 12], ![0, 15, 10, 13, 9, 8], ![0, 15, 10, 13, 8, 12], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 10, 13, 12], ![0, 15, 16, 17, 10, 13], ![0, 15, 17, 10, 2, 9], ![0, 15, 17, 10, 13, 9], ![0, 15, 17, 18, 2, 9], ![0, 19, 17, 10, 2, 9], ![0, 19, 17, 10, 13, 9], ![0, 19, 17, 18, 2, 9], ![0, 19, 20, 18, 2, 9], ![0, 21, 14, 10, 2, 9], ![0, 21, 14, 10, 13, 9], ![0, 21, 14, 2, 4, 5], ![0, 21, 14, 2, 9, 5], ![0, 21, 19, 10, 2, 9], ![0, 21, 19, 10, 13, 9], ![0, 21, 19, 20, 2, 9], ![0, 21, 19, 14, 10, 13], ![0, 16, 1, 10, 11, 12], ![0, 16, 1, 10, 13, 12], ![0, 16, 1, 14, 10, 13], ![0, 16, 19, 14, 10, 13], ![0, 16, 19, 17, 10, 13]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 69⟩, ⟨23, 0⟩, ⟨0, 24⟩], ⟨0, 68856⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 12⟩], ⟨0, 34428⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 14, 34], [4, 5, 15, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 45⟩], ⟨0, 132900⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 96⟩, ⟨0, 1⟩, ⟨0, 97⟩, ⟨0, 97⟩], ⟨0, 174600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 92⟩], ⟨0, 164484⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨17, 0⟩, ⟨81, 0⟩, ⟨51, 0⟩], ⟨146484, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 245⟩, ⟨0, 49⟩, ⟨0, 241⟩, ⟨0, 147⟩], ⟨0, 427188⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [6, 7, 12, 32], [10, 11, 13, 33]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨146484, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨245, 0⟩, ⟨0, 0⟩, ⟨290, 0⟩, ⟨147, 0⟩], ⟨427188, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [8, 9, 18, 19, 22, 40], [10, 11, 20, 21, 23, 41]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 233⟩, ⟨0, 47⟩, ⟨0, 231⟩, ⟨0, 141⟩], ⟨0, 409644⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [12, 13, 32, 33], [14, 15, 34, 35]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [16, 17], [20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨96, 0⟩, ⟨0, 0⟩, ⟨91, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨98136, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨97, 0⟩, ⟨5, 0⟩, ⟨92, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨108252, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5612, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨45, 0⟩, ⟨0, 98⟩], ⟨0, 68496⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [22, 23, 40, 41], [24, 42]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [25, 28], [26, 29]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [25, 26, 28, 29], [27, 30]⟩,
      ⟨⟨![⟨96, 0⟩, ⟨0, 0⟩, ⟨91, 0⟩, ⟨0, 5⟩, ⟨0, 101⟩], ⟨33624, 0⟩⟩, [28, 29, 30], [31]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [28, 29, 30, 31], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨29980, 0⟩⟩, [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12804, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 9⟩], ⟨0, 12804⟩⟩, [36, 37], [38]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4268, 0⟩⟩, [36, 37, 38], [39]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 98⟩, ⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 235⟩], ⟨0, 269044⟩⟩, [40, 41, 42], [43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 4⟩, ⟨0, 102⟩, ⟨0, 245⟩], ⟨0, 280268⟩⟩, [40, 41, 42], [44]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 245⟩], ⟨0, 277628⟩⟩, [43], [44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [13, 13, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [16, 17, 17, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [17, 17, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [18, 15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [15, 15, 15, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [14, 19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [28, 17, 17, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [17, 17, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [29, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [17, 30, 31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [30, 31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [31, 31, 31, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [32, 33, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [33, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27], [32, 33, 34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [33, 34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [34, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36], [14, 19, 19, 5, 5, 5, 8, 37, 37, 37, 37, 37], [19, 19, 5, 5, 5, 8, 37, 37, 37, 37, 37], [2, 5, 5, 5, 8, 37, 37, 37, 37, 37], [5, 5, 5, 8, 37, 37, 37, 37, 37], [38, 39, 40, 37, 37, 37, 37, 37], [39, 40, 37, 37, 37, 37, 37], [40, 37, 37, 37, 37, 37], [37, 37, 37, 37, 37], [17, 30, 41, 42], [30, 41, 42], [41, 42], [43], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0622 w150MassD6Chunk0622_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0623 w150MassD6Chunk0623_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0624 w150MassD6Chunk0624_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0625 w150MassD6Chunk0625_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316784770697036528366967644190054981194429235200⟩

theorem w150D6Packet0349_misc : w150D6Packet0349Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0349_vertices01 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices02 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices03 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices04 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices05 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices06 : sliceAll w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0349_vertices_all : sliceLedger w150D6Packet0349Packet.geometry.vertices (fastVertexTest w150D6Packet0349Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_vertices01, w150D6Packet0349_vertices02, w150D6Packet0349_vertices03, w150D6Packet0349_vertices04, w150D6Packet0349_vertices05, w150D6Packet0349_vertices06] <;> decide

theorem w150D6Packet0349_vertices_all_standard : sliceLedger w150D6Packet0349Packet.geometry.vertices (w150D6Packet0349Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0349_vertices_all

theorem w150D6Packet0349_planes01 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes02 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes03 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes04 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes05 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes06 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes07 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes08 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes09 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes10 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes11 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes12 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes13 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes14 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0349_planes15 : sliceAll w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 42 2 = true := by
  decide +kernel

theorem w150D6Packet0349_planes_all : sliceLedger w150D6Packet0349Packet.geometry.planes (fun G => G.check w150D6Packet0349Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_planes01, w150D6Packet0349_planes02, w150D6Packet0349_planes03, w150D6Packet0349_planes04, w150D6Packet0349_planes05, w150D6Packet0349_planes06, w150D6Packet0349_planes07, w150D6Packet0349_planes08, w150D6Packet0349_planes09, w150D6Packet0349_planes10, w150D6Packet0349_planes11, w150D6Packet0349_planes12, w150D6Packet0349_planes13, w150D6Packet0349_planes14, w150D6Packet0349_planes15] <;> decide

theorem w150D6Packet0349_pairs01 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs02 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs03 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs04 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs05 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs06 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs07 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs08 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs09 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs10 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs11 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs12 : sliceAll (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0349_pairs_all : sliceLedger (List.range w150D6Packet0349Packet.geometry.faces.length) w150D6Packet0349Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_pairs01, w150D6Packet0349_pairs02, w150D6Packet0349_pairs03, w150D6Packet0349_pairs04, w150D6Packet0349_pairs05, w150D6Packet0349_pairs06, w150D6Packet0349_pairs07, w150D6Packet0349_pairs08, w150D6Packet0349_pairs09, w150D6Packet0349_pairs10, w150D6Packet0349_pairs11, w150D6Packet0349_pairs12] <;> decide

theorem w150D6Packet0349_volumes01 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes02 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes03 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes04 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes05 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes06 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes07 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes08 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes09 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes10 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes11 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes12 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes13 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes14 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes15 : sliceAll (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0349_volumes_all : sliceLedger (List.finRange w150D6Packet0349Packet.masses.length) (w150D6Packet0349Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0349_volumes01, w150D6Packet0349_volumes02, w150D6Packet0349_volumes03, w150D6Packet0349_volumes04, w150D6Packet0349_volumes05, w150D6Packet0349_volumes06, w150D6Packet0349_volumes07, w150D6Packet0349_volumes08, w150D6Packet0349_volumes09, w150D6Packet0349_volumes10, w150D6Packet0349_volumes11, w150D6Packet0349_volumes12, w150D6Packet0349_volumes13, w150D6Packet0349_volumes14, w150D6Packet0349_volumes15] <;> decide

def w150D6Packet0349 : List (ChamberPacket 5) := [w150D6Packet0349Packet]

theorem w150D6Packet0349_checked : w150D6Packet0349.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0349_misc w150D6Packet0349_vertices_all_standard w150D6Packet0349_planes_all w150D6Packet0349_pairs_all w150D6Packet0349_volumes_all, rfl⟩

theorem w150D6Packet0349_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0349) 32651735040000000000000 3525120000 = true := by decide +kernel


end Goldbach.DS7.Finite
