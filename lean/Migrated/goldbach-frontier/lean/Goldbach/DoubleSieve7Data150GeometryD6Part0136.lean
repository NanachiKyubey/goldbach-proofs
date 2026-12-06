import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part032
import Goldbach.DoubleSieve7Data150MassD6Part033
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0136Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11239, 11527, 12106, 13898, 14919, 19111], 23⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 9, 3, 4, 10], ![0, 1, 9, 3, 10, 11], ![0, 1, 9, 2, 3, 4], ![0, 12, 8, 7, 6, 5], ![0, 12, 13, 8, 7, 6], ![0, 12, 14, 15, 16, 5], ![0, 12, 14, 15, 7, 5], ![0, 12, 14, 7, 6, 5], ![0, 12, 14, 13, 7, 6], ![0, 17, 1, 9, 10, 11], ![0, 17, 18, 1, 9, 11], ![0, 18, 1, 2, 3, 6], ![0, 18, 1, 2, 7, 6], ![0, 18, 1, 8, 7, 6], ![0, 18, 1, 9, 3, 11], ![0, 18, 1, 9, 2, 3], ![0, 18, 13, 8, 7, 6], ![0, 18, 19, 2, 3, 6], ![0, 18, 19, 2, 7, 6], ![0, 18, 19, 13, 7, 6], ![0, 20, 21, 22, 4, 5], ![0, 20, 21, 22, 16, 5], ![0, 20, 21, 2, 4, 5], ![0, 20, 21, 2, 7, 5], ![0, 20, 21, 15, 16, 5], ![0, 20, 21, 15, 7, 5], ![0, 20, 2, 3, 4, 5], ![0, 20, 2, 3, 6, 5], ![0, 20, 2, 7, 6, 5], ![0, 20, 14, 15, 16, 5], ![0, 20, 14, 15, 7, 5], ![0, 20, 14, 7, 6, 5], ![0, 20, 14, 13, 7, 6], ![0, 20, 19, 2, 3, 6], ![0, 20, 19, 2, 7, 6], ![0, 20, 19, 13, 7, 6]], [
      ⟨⟨![⟨130, 0⟩, ⟨1026, 0⟩, ⟨1785, 0⟩, ⟨2601, 0⟩, ⟨0, 896⟩], ⟨2487816, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨1026, 0⟩, ⟨1785, 0⟩, ⟨2601, 0⟩, ⟨1904, 0⟩], ⟨4335816, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨105, 0⟩, ⟨153, 0⟩, ⟨112, 0⟩], ⟨255048, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 341⟩, ⟨0, 0⟩], ⟨0, 415848⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨29, 0⟩, ⟨21, 0⟩], ⟨50376, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 13], [8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 42⟩, ⟨0, 50⟩, ⟨0, 21⟩], ⟨0, 73812⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 357⟩, ⟨289, 0⟩, ⟨0, 630⟩], ⟨0, 128568⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨341, 0⟩, ⟨357, 0⟩, ⟨341, 0⟩, ⟨0, 0⟩], ⟨415848, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 45000⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [7, 8, 9, 10, 11, 12], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [7, 8, 9, 10, 11, 12], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩], ⟨60168, 0⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [9, 28, 33], [10, 29, 34]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [9, 10, 33, 34], [11, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 65448⟩⟩, [9, 10, 33, 34], [12, 36]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 5⟩, ⟨0, 30⟩], ⟨0, 56520⟩⟩, [11, 35], [12, 36]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 17⟩], ⟨14292, 0⟩⟩, [13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [13, 14], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨875, 0⟩, ⟨357, 0⟩, ⟨1190, 0⟩, ⟨0, 289⟩], ⟨1172592, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨231, 0⟩, ⟨105, 0⟩, ⟨350, 0⟩, ⟨0, 85⟩], ⟨344880, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 315⟩, ⟨0, 357⟩, ⟨0, 630⟩, ⟨289, 0⟩], ⟨0, 547632⟩⟩, [15, 16], [18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨21, 0⟩, ⟨84, 0⟩, ⟨0, 34⟩], ⟨75456, 0⟩⟩, [15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨21, 0⟩, ⟨294, 0⟩, ⟨0, 289⟩], ⟨172656, 0⟩⟩, [15, 16, 17, 18, 19], [21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 42⟩, ⟨0, 105⟩, ⟨34, 0⟩], ⟨0, 98892⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨630, 0⟩, ⟨357, 0⟩, ⟨630, 0⟩, ⟨0, 289⟩], ⟨547632, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨63, 0⟩, ⟨0, 231⟩, ⟨0, 294⟩, ⟨0, 391⟩], ⟨0, 538416⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [21, 37], [22, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨21, 0⟩, ⟨15, 0⟩, ⟨40, 0⟩, ⟨0, 0⟩], ⟨44640, 0⟩⟩, [21, 22, 37, 38], [23, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [24, 26, 27, 30, 31, 32], [25, 28, 29, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 18⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 63312⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 14796⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 63312⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 14796⟩⟩, [24, 25, 26, 27, 28, 29], [33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 57732⟩⟩, [24, 25, 26, 27, 28, 29], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨15, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨32, 0⟩, ⟨171, 0⟩, ⟨371, 0⟩, ⟨0, 136⟩], ⟨183108, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨114648, 0⟩⟩, [30, 31], [32]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨8, 0⟩, ⟨0, 21⟩, ⟨29, 0⟩, ⟨0, 34⟩], ⟨0, 25368⟩⟩, [30, 31, 32], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 29⟩, ⟨0, 46⟩], ⟨0, 110472⟩⟩, [33, 34, 35, 36], [37, 38, 39]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 15, 15, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 17, 18, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 18, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [19, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [23, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [30, 30, 30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [31, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [39, 33, 33, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [33, 33, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [16, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [36, 36, 36, 37, 37, 37, 37, 38, 38, 38], [40, 41, 33, 33, 33, 33, 42, 42, 42], [41, 33, 33, 33, 33, 42, 42, 42], [33, 33, 33, 33, 42, 42, 42], [16, 17, 18, 43, 43, 43], [17, 18, 43, 43, 43], [19, 43, 43, 43], [43, 43, 43], [31, 32], [32], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0191 w150MassD6Chunk0191_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0192 w150MassD6Chunk0192_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0193 w150MassD6Chunk0193_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0194 w150MassD6Chunk0194_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0195 w150MassD6Chunk0195_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250092581875876529097386390280289104888660320885987044491264⟩

theorem w150D6Packet0136_misc : w150D6Packet0136Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0136_vertices01 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices02 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices03 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices04 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices05 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices06 : sliceAll w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 20 3 = true := by
  decide +kernel

theorem w150D6Packet0136_vertices_all : sliceLedger w150D6Packet0136Packet.geometry.vertices (fastVertexTest w150D6Packet0136Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_vertices01, w150D6Packet0136_vertices02, w150D6Packet0136_vertices03, w150D6Packet0136_vertices04, w150D6Packet0136_vertices05, w150D6Packet0136_vertices06] <;> decide

theorem w150D6Packet0136_vertices_all_standard : sliceLedger w150D6Packet0136Packet.geometry.vertices (w150D6Packet0136Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0136_vertices_all

theorem w150D6Packet0136_planes01 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes02 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes03 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes04 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes05 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes06 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes07 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes08 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes09 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes10 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes11 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes12 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes13 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes14 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0136_planes15 : sliceAll w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 42 2 = true := by
  decide +kernel

theorem w150D6Packet0136_planes_all : sliceLedger w150D6Packet0136Packet.geometry.planes (fun G => G.check w150D6Packet0136Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_planes01, w150D6Packet0136_planes02, w150D6Packet0136_planes03, w150D6Packet0136_planes04, w150D6Packet0136_planes05, w150D6Packet0136_planes06, w150D6Packet0136_planes07, w150D6Packet0136_planes08, w150D6Packet0136_planes09, w150D6Packet0136_planes10, w150D6Packet0136_planes11, w150D6Packet0136_planes12, w150D6Packet0136_planes13, w150D6Packet0136_planes14, w150D6Packet0136_planes15] <;> decide

theorem w150D6Packet0136_pairs01 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs02 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs03 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs04 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs05 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs06 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs07 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs08 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs09 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs10 : sliceAll (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0136_pairs_all : sliceLedger (List.range w150D6Packet0136Packet.geometry.faces.length) w150D6Packet0136Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_pairs01, w150D6Packet0136_pairs02, w150D6Packet0136_pairs03, w150D6Packet0136_pairs04, w150D6Packet0136_pairs05, w150D6Packet0136_pairs06, w150D6Packet0136_pairs07, w150D6Packet0136_pairs08, w150D6Packet0136_pairs09, w150D6Packet0136_pairs10] <;> decide

theorem w150D6Packet0136_volumes01 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes02 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes03 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes04 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes05 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes06 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes07 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes08 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes09 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes10 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes11 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes12 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes13 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes14 : sliceAll (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0136_volumes_all : sliceLedger (List.finRange w150D6Packet0136Packet.masses.length) (w150D6Packet0136Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0136_volumes01, w150D6Packet0136_volumes02, w150D6Packet0136_volumes03, w150D6Packet0136_volumes04, w150D6Packet0136_volumes05, w150D6Packet0136_volumes06, w150D6Packet0136_volumes07, w150D6Packet0136_volumes08, w150D6Packet0136_volumes09, w150D6Packet0136_volumes10, w150D6Packet0136_volumes11, w150D6Packet0136_volumes12, w150D6Packet0136_volumes13, w150D6Packet0136_volumes14] <;> decide

def w150D6Packet0136 : List (ChamberPacket 5) := [w150D6Packet0136Packet]

theorem w150D6Packet0136_checked : w150D6Packet0136.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0136_misc w150D6Packet0136_vertices_all_standard w150D6Packet0136_planes_all w150D6Packet0136_pairs_all w150D6Packet0136_volumes_all, rfl⟩

theorem w150D6Packet0136_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0136) 32651735040000000000000 2438717236200 = true := by decide +kernel


end Goldbach.DS7.Finite
