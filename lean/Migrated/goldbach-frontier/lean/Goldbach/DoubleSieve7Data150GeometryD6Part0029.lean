import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0029Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11520, 12036, 12156, 12582, 13302, 14004], 21⟩, [⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 6, 3, 5], ![0, 1, 11, 6, 5, 7], ![0, 1, 11, 5, 10, 7], ![0, 1, 11, 5, 12, 10], ![0, 1, 11, 9, 6, 7], ![0, 1, 11, 9, 10, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 5, 7], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 16, 8, 2, 6, 7], ![0, 16, 8, 9, 6, 7], ![0, 16, 8, 9, 10, 7], ![0, 16, 13, 2, 6, 7], ![0, 16, 13, 14, 6, 7], ![0, 16, 13, 14, 15, 7], ![0, 16, 17, 9, 6, 7], ![0, 16, 17, 9, 10, 7], ![0, 16, 17, 14, 6, 7], ![0, 16, 17, 14, 15, 7], ![0, 16, 17, 18, 10, 7], ![0, 16, 17, 18, 15, 7], ![0, 19, 11, 6, 3, 5], ![0, 19, 11, 6, 5, 7], ![0, 19, 11, 5, 10, 7], ![0, 19, 11, 5, 12, 10], ![0, 19, 11, 9, 6, 7], ![0, 19, 11, 9, 10, 7], ![0, 19, 14, 6, 3, 5], ![0, 19, 14, 6, 5, 7], ![0, 19, 14, 15, 5, 7], ![0, 19, 20, 5, 10, 7], ![0, 19, 20, 5, 12, 10], ![0, 19, 20, 15, 5, 7], ![0, 19, 20, 18, 10, 7], ![0, 19, 20, 18, 15, 7], ![0, 19, 17, 9, 6, 7], ![0, 19, 17, 9, 10, 7], ![0, 19, 17, 14, 6, 7], ![0, 19, 17, 14, 15, 7], ![0, 19, 17, 18, 10, 7], ![0, 19, 17, 18, 15, 7]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 68400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 47700⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [12, 13, 14, 15, 16, 17, 36, 37, 38, 41]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 51120⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 23⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 68400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [3, 18], [4, 5, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [4, 10, 19, 24, 34, 44], [5, 11, 20, 25, 35, 45]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 17⟩, ⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 62520⟩⟩, [6, 30], [7, 31]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [6, 7, 30, 31], [8, 9, 32, 33]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42960⟩⟩, [6, 7, 30, 31], [10, 11, 34, 35]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨26, 0⟩, ⟨18, 0⟩], ⟨52140, 0⟩⟩, [8, 32], [9, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4740⟩⟩, [8, 9, 32, 33, 39, 40, 41, 42, 43], [10, 11, 34, 35, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 66120⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 39120⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 46560⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 22020⟩⟩, [12, 13, 14, 15, 16, 17], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 23⟩], ⟨0, 66120⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 39120⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨30600, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [22, 26, 46], [23, 27, 47]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨27000, 0⟩⟩, [24, 25, 44, 45], [26, 27, 46, 47]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [24, 25, 44, 45], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [26, 27, 46, 47], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨23400, 0⟩⟩, [28, 42, 48], [29, 43, 49]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [30, 31, 32, 33, 34, 35], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 46380⟩⟩, [30, 31, 32, 33, 34, 35], [44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 15⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 60240⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 36840⟩⟩, [36, 37], [38]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 22020⟩⟩, [36, 37, 38], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 41820⟩⟩, [36, 37, 38], [44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨41640, 0⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 41640⟩⟩, [39, 40], [42, 43]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 37080⟩⟩, [41], [42, 43]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 14, 14, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [21, 21, 21, 22, 22, 22, 22, 22, 22, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 23, 24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 24, 24, 24, 24, 24, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 26, 26, 27, 27, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [26, 26, 27, 27, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 28, 28, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [28, 28, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [29, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 11, 11, 12, 12, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [11, 11, 12, 12, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [13, 14, 14, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [14, 14, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [9, 3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [3, 3, 3, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31], [32, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35], [36, 3, 37, 37, 14, 14, 14, 14, 14, 14], [3, 37, 37, 14, 14, 14, 14, 14, 14], [38, 38, 14, 14, 14, 14, 14, 14], [29, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [9, 26, 26, 27, 27], [26, 26, 27, 27], [25, 28, 28], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0032 w150MassD6Chunk0032_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159022782282045688042028305146623327309295255552⟩

theorem w150D6Packet0029_misc : w150D6Packet0029Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0029_vertices01 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices02 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices03 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices04 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices05 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices06 : sliceAll w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 20 1 = true := by
  decide +kernel

theorem w150D6Packet0029_vertices_all : sliceLedger w150D6Packet0029Packet.geometry.vertices (fastVertexTest w150D6Packet0029Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_vertices01, w150D6Packet0029_vertices02, w150D6Packet0029_vertices03, w150D6Packet0029_vertices04, w150D6Packet0029_vertices05, w150D6Packet0029_vertices06] <;> decide

theorem w150D6Packet0029_vertices_all_standard : sliceLedger w150D6Packet0029Packet.geometry.vertices (w150D6Packet0029Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0029_vertices_all

theorem w150D6Packet0029_planes01 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes02 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes03 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes04 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes05 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes06 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes07 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes08 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes09 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes10 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes11 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes12 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes13 : sliceAll w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0029_planes_all : sliceLedger w150D6Packet0029Packet.geometry.planes (fun G => G.check w150D6Packet0029Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_planes01, w150D6Packet0029_planes02, w150D6Packet0029_planes03, w150D6Packet0029_planes04, w150D6Packet0029_planes05, w150D6Packet0029_planes06, w150D6Packet0029_planes07, w150D6Packet0029_planes08, w150D6Packet0029_planes09, w150D6Packet0029_planes10, w150D6Packet0029_planes11, w150D6Packet0029_planes12, w150D6Packet0029_planes13] <;> decide

theorem w150D6Packet0029_pairs01 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs02 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs03 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs04 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs05 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs06 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs07 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs08 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs09 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs10 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs11 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs12 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs13 : sliceAll (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 48 2 = true := by
  decide +kernel

theorem w150D6Packet0029_pairs_all : sliceLedger (List.range w150D6Packet0029Packet.geometry.faces.length) w150D6Packet0029Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_pairs01, w150D6Packet0029_pairs02, w150D6Packet0029_pairs03, w150D6Packet0029_pairs04, w150D6Packet0029_pairs05, w150D6Packet0029_pairs06, w150D6Packet0029_pairs07, w150D6Packet0029_pairs08, w150D6Packet0029_pairs09, w150D6Packet0029_pairs10, w150D6Packet0029_pairs11, w150D6Packet0029_pairs12, w150D6Packet0029_pairs13] <;> decide

theorem w150D6Packet0029_volumes01 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes02 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes03 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes04 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes05 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes06 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes07 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes08 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes09 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes10 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes11 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes12 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes13 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes14 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes15 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes16 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes17 : sliceAll (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0029_volumes_all : sliceLedger (List.finRange w150D6Packet0029Packet.masses.length) (w150D6Packet0029Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0029_volumes01, w150D6Packet0029_volumes02, w150D6Packet0029_volumes03, w150D6Packet0029_volumes04, w150D6Packet0029_volumes05, w150D6Packet0029_volumes06, w150D6Packet0029_volumes07, w150D6Packet0029_volumes08, w150D6Packet0029_volumes09, w150D6Packet0029_volumes10, w150D6Packet0029_volumes11, w150D6Packet0029_volumes12, w150D6Packet0029_volumes13, w150D6Packet0029_volumes14, w150D6Packet0029_volumes15, w150D6Packet0029_volumes16, w150D6Packet0029_volumes17] <;> decide

def w150D6Packet0029 : List (ChamberPacket 5) := [w150D6Packet0029Packet]

theorem w150D6Packet0029_checked : w150D6Packet0029.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0029_misc w150D6Packet0029_vertices_all_standard w150D6Packet0029_planes_all w150D6Packet0029_pairs_all w150D6Packet0029_volumes_all, rfl⟩

theorem w150D6Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0029) 32651735040000000000000 68980896000 = true := by decide +kernel


end Goldbach.DS7.Finite
