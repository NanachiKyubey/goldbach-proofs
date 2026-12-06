import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD5Part013
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0114Packet : ChamberPacket 4 :=
  ⟨⟨⟨![11196, 13040, 15316, 16468, 26780], 23⟩, [⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 4, 10], ![0, 7, 11, 9, 10], ![0, 7, 11, 12, 9], ![0, 7, 11, 3, 4], ![0, 7, 11, 4, 10], ![0, 13, 8, 9, 10], ![0, 13, 8, 4, 10], ![0, 13, 14, 9, 10], ![0, 13, 14, 15, 10], ![0, 13, 4, 15, 10], ![0, 13, 4, 16, 15], ![0, 17, 7, 8, 9], ![0, 17, 7, 12, 9], ![0, 17, 13, 8, 9], ![0, 17, 13, 14, 9], ![0, 17, 18, 12, 9], ![0, 17, 18, 14, 9], ![0, 17, 18, 19, 14], ![0, 17, 20, 13, 14], ![0, 17, 20, 19, 14], ![0, 17, 7, 2, 4], ![0, 17, 7, 8, 4], ![0, 17, 5, 2, 4], ![0, 17, 5, 6, 4], ![0, 17, 13, 8, 4], ![0, 17, 13, 4, 16], ![0, 17, 21, 13, 16], ![0, 17, 21, 20, 13], ![0, 17, 21, 6, 4], ![0, 17, 21, 4, 16], ![0, 21, 13, 14, 15], ![0, 21, 13, 16, 15], ![0, 21, 22, 14, 15], ![0, 21, 22, 19, 14], ![0, 21, 20, 13, 14], ![0, 21, 20, 19, 14]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15240, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨42372, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨57600, 0⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨3, 0⟩], ⟨16824, 0⟩⟩, [0, 1, 2], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨26448, 0⟩⟩, [0, 1, 2], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨89, 0⟩], ⟨125724, 0⟩⟩, [0, 1, 2], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨5340, 0⟩⟩, [1, 27], [2, 28]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨32, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨91404, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1543, 0⟩, ⟨854, 0⟩, ⟨663, 0⟩, ⟨663, 0⟩], ⟨2160972, 0⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨51, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨118536, 0⟩⟩, [3], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨5388, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 27132⟩⟩, [3, 4, 5, 6, 7, 8, 9], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨0, 40944⟩⟩, [3, 4, 5, 6, 7, 8, 9], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [4, 6, 7], [5, 8, 9]⟩,
      ⟨⟨![⟨128, 0⟩, ⟨76, 0⟩, ⟨0, 0⟩, ⟨0, 663⟩], ⟨0, 339660⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 26⟩, ⟨0, 39⟩], ⟨0, 37140⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨34, 0⟩, ⟨0, 51⟩], ⟨0, 12036⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨56916, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 255⟩, ⟨13, 0⟩], ⟨0, 161640⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 255⟩, ⟨26, 0⟩], ⟨0, 154980⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨0, 1⟩], ⟨1560, 0⟩⟩, [10, 11, 12, 13, 14, 15, 35, 36, 37], [16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 41040⟩⟩, [10, 11, 12, 13, 14, 15], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [10, 11, 12, 13, 14, 15], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 10⟩], ⟨0, 63828⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨76, 0⟩, ⟨0, 153⟩], ⟨0, 46884⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨8, 0⟩], ⟨3684, 0⟩⟩, [16, 17, 20], [18, 19, 21]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 153⟩, ⟨455, 0⟩, ⟨0, 0⟩], ⟨188580, 0⟩⟩, [16, 17], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨32, 0⟩], ⟨0, 73188⟩⟩, [16, 17, 20], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 55⟩, ⟨173, 0⟩, ⟨0, 19⟩], ⟨61968, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 53⟩, ⟨175, 0⟩, ⟨0, 35⟩], ⟨54600, 0⟩⟩, [18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 19⟩], ⟨0, 107664⟩⟩, [18, 19, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨33, 0⟩, ⟨0, 385⟩, ⟨42, 0⟩], ⟨0, 225708⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 17⟩, ⟨135, 0⟩, ⟨0, 17⟩], ⟨72288, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨57, 0⟩], ⟨66804, 0⟩⟩, [25, 27, 28], [26, 33, 34]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 19⟩, ⟨0, 304⟩, ⟨0, 304⟩], ⟨0, 450300⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨152, 0⟩], ⟨84132, 0⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 1045⟩, ⟨0, 0⟩, ⟨608, 0⟩], ⟨0, 613092⟩⟩, [25, 26], [31, 32]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨0, 57⟩, ⟨0, 304⟩, ⟨0, 0⟩], ⟨0, 282036⟩⟩, [25, 26], [33, 34]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩], ⟨54948, 0⟩⟩, [25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨19, 0⟩, ⟨342, 0⟩, ⟨361, 0⟩], ⟨517104, 0⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨1083, 0⟩], ⟨1509588, 0⟩⟩, [27, 28], [31, 32]⟩,
      ⟨⟨![⟨0, 1798⟩, ⟨0, 1045⟩, ⟨0, 5814⟩, ⟨0, 361⟩], ⟨0, 5593752⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 1045⟩, ⟨0, 0⟩, ⟨0, 361⟩], ⟨0, 1268136⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 114⟩, ⟨0, 19⟩], ⟨0, 116280⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 1045⟩, ⟨5225, 0⟩, ⟨0, 361⟩], ⟨2619264, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 0⟩, ⟨0, 1045⟩, ⟨0, 114⟩], ⟨0, 854544⟩⟩, [31, 32], [33, 34]⟩,
      ⟨⟨![⟨1794, 0⟩, ⟨969, 0⟩, ⟨6194, 0⟩, ⟨1539, 0⟩], ⟨6598320, 0⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨187, 0⟩, ⟨0, 935⟩, ⟨35, 0⟩], ⟨0, 511512⟩⟩, [35], [36]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 187⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 105588⟩⟩, [35, 36], [37, 38]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨110, 0⟩, ⟨385, 0⟩, ⟨0, 42⟩], ⟨225708, 0⟩⟩, [37, 38], [39, 40]⟩,
      ⟨⟨![⟨385, 0⟩, ⟨0, 935⟩, ⟨0, 935⟩, ⟨0, 23⟩], ⟨0, 925248⟩⟩, [39], [40]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 16, 16, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 16, 16, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 14, 14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [19, 20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [21, 25, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [25, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [27, 28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [33, 34, 34, 34, 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [34, 34, 34, 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [28, 30, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [35, 36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [36, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32], [38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 43, 43, 43], [39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 43, 43, 43], [6, 44, 44, 45, 45, 38, 38, 43, 43, 43, 43, 43, 43], [44, 44, 45, 45, 38, 38, 43, 43, 43, 43, 43, 43], [46, 47, 47, 48, 48, 43, 43, 43, 43, 43, 43], [47, 47, 48, 48, 43, 43, 43, 43, 43, 43], [49, 50, 50, 43, 43, 43, 43, 43, 43], [50, 50, 43, 43, 43, 43, 43, 43], [51, 43, 43, 43, 43, 43, 43], [43, 43, 43, 43, 43, 43], [52, 53, 53, 22, 22], [53, 53, 22, 22], [22, 54, 54], [54, 54], [55], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨13, by decide⟩],
    14134775254479530674266542114492857104028273698406843189904079986523897856⟩

theorem w150D5Packet0114_misc : w150D5Packet0114Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D5Packet0114_vertices01 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices02 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices03 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices04 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices05 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices06 : sliceAll w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 20 3 = true := by
  decide +kernel

theorem w150D5Packet0114_vertices_all : sliceLedger w150D5Packet0114Packet.geometry.vertices (fastVertexTest w150D5Packet0114Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_vertices01, w150D5Packet0114_vertices02, w150D5Packet0114_vertices03, w150D5Packet0114_vertices04, w150D5Packet0114_vertices05, w150D5Packet0114_vertices06] <;> decide

theorem w150D5Packet0114_vertices_all_standard : sliceLedger w150D5Packet0114Packet.geometry.vertices (w150D5Packet0114Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D5Packet0114_vertices_all

theorem w150D5Packet0114_planes01 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes02 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes03 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes04 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes05 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes06 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes07 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes08 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes09 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes10 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes11 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes12 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes13 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes14 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes15 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes16 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes17 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 48 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes18 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 51 3 = true := by
  decide +kernel

theorem w150D5Packet0114_planes19 : sliceAll w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 54 2 = true := by
  decide +kernel

theorem w150D5Packet0114_planes_all : sliceLedger w150D5Packet0114Packet.geometry.planes (fun G => G.check w150D5Packet0114Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_planes01, w150D5Packet0114_planes02, w150D5Packet0114_planes03, w150D5Packet0114_planes04, w150D5Packet0114_planes05, w150D5Packet0114_planes06, w150D5Packet0114_planes07, w150D5Packet0114_planes08, w150D5Packet0114_planes09, w150D5Packet0114_planes10, w150D5Packet0114_planes11, w150D5Packet0114_planes12, w150D5Packet0114_planes13, w150D5Packet0114_planes14, w150D5Packet0114_planes15, w150D5Packet0114_planes16, w150D5Packet0114_planes17, w150D5Packet0114_planes18, w150D5Packet0114_planes19] <;> decide

theorem w150D5Packet0114_pairs01 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs02 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs03 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs04 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs05 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs06 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs07 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs08 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs09 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs10 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs11 : sliceAll (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 40 1 = true := by
  decide +kernel

theorem w150D5Packet0114_pairs_all : sliceLedger (List.range w150D5Packet0114Packet.geometry.faces.length) w150D5Packet0114Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_pairs01, w150D5Packet0114_pairs02, w150D5Packet0114_pairs03, w150D5Packet0114_pairs04, w150D5Packet0114_pairs05, w150D5Packet0114_pairs06, w150D5Packet0114_pairs07, w150D5Packet0114_pairs08, w150D5Packet0114_pairs09, w150D5Packet0114_pairs10, w150D5Packet0114_pairs11] <;> decide

theorem w150D5Packet0114_volumes01 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes02 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes03 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes04 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes05 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes06 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes07 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes08 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes09 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes10 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes11 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes12 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes13 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes14 : sliceAll (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 2 = true := by
  decide +kernel

theorem w150D5Packet0114_volumes_all : sliceLedger (List.finRange w150D5Packet0114Packet.masses.length) (w150D5Packet0114Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D5Packet0114_volumes01, w150D5Packet0114_volumes02, w150D5Packet0114_volumes03, w150D5Packet0114_volumes04, w150D5Packet0114_volumes05, w150D5Packet0114_volumes06, w150D5Packet0114_volumes07, w150D5Packet0114_volumes08, w150D5Packet0114_volumes09, w150D5Packet0114_volumes10, w150D5Packet0114_volumes11, w150D5Packet0114_volumes12, w150D5Packet0114_volumes13, w150D5Packet0114_volumes14] <;> decide

def w150D5Packet0114 : List (ChamberPacket 4) := [w150D5Packet0114Packet]

theorem w150D5Packet0114_checked : w150D5Packet0114.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D5Packet0114_misc w150D5Packet0114_vertices_all_standard w150D5Packet0114_planes_all w150D5Packet0114_pairs_all w150D5Packet0114_volumes_all, rfl⟩

theorem w150D5Packet0114_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0114) 96745881600000000 3083340288 = true := by decide +kernel


end Goldbach.DS7.Finite
