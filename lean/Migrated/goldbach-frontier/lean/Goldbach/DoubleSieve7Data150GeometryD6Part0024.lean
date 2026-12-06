import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part004
import Goldbach.DoubleSieve7Data150MassD6Part005
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0024Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10482, 10926, 12006, 12393, 12849, 13344], 20⟩, [⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 8, 6, 4], ![0, 1, 2, 8, 4, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 2, 10, 11, 9], ![0, 1, 2, 4, 11, 9], ![0, 1, 2, 4, 7, 11], ![0, 1, 4, 11, 9, 12], ![0, 1, 4, 5, 11, 12], ![0, 1, 4, 5, 7, 11], ![0, 13, 4, 11, 9, 12], ![0, 13, 4, 5, 11, 12], ![0, 13, 4, 5, 7, 11], ![0, 13, 14, 11, 9, 12], ![0, 13, 14, 15, 16, 12], ![0, 13, 14, 15, 9, 12], ![0, 13, 15, 16, 5, 12], ![0, 13, 15, 4, 5, 12], ![0, 13, 15, 4, 9, 12], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 4], ![0, 17, 2, 4, 5, 7], ![0, 17, 13, 4, 5, 7], ![0, 17, 2, 8, 6, 4], ![0, 17, 2, 8, 4, 9], ![0, 17, 2, 10, 8, 9], ![0, 17, 2, 10, 11, 9], ![0, 17, 2, 4, 11, 9], ![0, 17, 2, 4, 7, 11], ![0, 17, 18, 8, 6, 4], ![0, 17, 18, 8, 4, 9], ![0, 17, 18, 15, 4, 9], ![0, 17, 19, 10, 8, 9], ![0, 17, 19, 10, 11, 9], ![0, 17, 19, 18, 8, 9], ![0, 17, 19, 18, 15, 9], ![0, 17, 19, 14, 11, 9], ![0, 17, 19, 14, 15, 9], ![0, 17, 13, 4, 11, 9], ![0, 17, 13, 4, 7, 11], ![0, 17, 13, 15, 4, 9], ![0, 17, 13, 14, 11, 9], ![0, 17, 13, 14, 15, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩], ⟨0, 19800⟩⟩, [0, 21], [1, 22]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 38244⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 22284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 26⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 97⟩], ⟨0, 296460⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 18540⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩], ⟨23400, 0⟩⟩, [5, 27, 34], [6, 28, 35]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨27, 0⟩], ⟨63444, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨286, 0⟩, ⟨143, 0⟩, ⟨364, 0⟩, ⟨241, 0⟩], ⟨697884, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨32208, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨50748, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨43872, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 43872⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [12, 13, 14], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15624, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨16, 0⟩, ⟨32, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨59496, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨7776, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨34848, 0⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 7776⟩⟩, [16, 19], [17, 20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨13536, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 11⟩, ⟨0, 19⟩], ⟨0, 54408⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 5⟩, ⟨0, 13⟩], ⟨0, 43608⟩⟩, [21, 22, 23], [24]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37104⟩⟩, [21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 336⟩, ⟨0, 193⟩, ⟨0, 364⟩, ⟨0, 169⟩, ⟨0, 273⟩], ⟨0, 781512⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 181⟩, ⟨0, 182⟩, ⟨0, 169⟩, ⟨0, 221⟩], ⟨0, 542856⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨0, 180⟩, ⟨0, 37⟩, ⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 104⟩], ⟨0, 299160⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 13704⟩⟩, [25, 26, 27, 28, 29, 30, 40, 41], [31, 32, 33, 42]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 217⟩, ⟨0, 221⟩, ⟨0, 169⟩, ⟨0, 221⟩], ⟨0, 583968⟩⟩, [25, 26, 27, 28, 29, 30], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 174⟩, ⟨0, 109⟩, ⟨0, 273⟩, ⟨0, 0⟩, ⟨0, 104⟩], ⟨0, 381384⟩⟩, [25, 26, 27, 28, 29, 30], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨25, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨60504, 0⟩⟩, [27, 28, 34, 35, 36, 37, 38, 39], [29, 30, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨132, 0⟩, ⟨275, 0⟩, ⟨143, 0⟩, ⟨338, 0⟩, ⟨234, 0⟩], ⟨665544, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 58008⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 34608⟩⟩, [31, 32], [33]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 20904⟩⟩, [31, 32, 33], [40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨27000, 0⟩⟩, [34, 35], [36, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨19800, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨23400, 0⟩⟩, [38, 43], [39, 44]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨192, 0⟩, ⟨208, 0⟩, ⟨169, 0⟩, ⟨169, 0⟩], ⟨523464, 0⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨0, 153⟩, ⟨0, 192⟩, ⟨0, 208⟩, ⟨0, 143⟩, ⟨0, 195⟩], ⟨0, 523464⟩⟩, [40, 41], [43, 44]⟩,
      ⟨⟨![⟨0, 157⟩, ⟨0, 144⟩, ⟨0, 156⟩, ⟨0, 143⟩, ⟨0, 195⟩], ⟨0, 468648⟩⟩, [42], [43, 44]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 21, 22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 22, 22, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 29, 29, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [29, 29, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [10, 34, 34, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [34, 34, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [35, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33], [36, 37, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [37, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39], [10, 40, 40, 41, 41, 34, 34, 34, 34, 34], [40, 40, 41, 41, 34, 34, 34, 34, 34], [42, 43, 43, 34, 34, 34, 34, 34], [43, 43, 34, 34, 34, 34, 34], [44, 34, 34, 34, 34, 34], [34, 34, 34, 34, 34], [45, 31, 46, 46], [31, 46, 46], [47, 47], [44], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0023 w150MassD6Chunk0023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0024 w150MassD6Chunk0024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0025 w150MassD6Chunk0025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0026 w150MassD6Chunk0026_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396909394241539959429990466114625684130409941565440⟩

theorem w150D6Packet0024_misc : w150D6Packet0024Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0024_vertices01 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0024_vertices02 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0024_vertices03 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0024_vertices04 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0024_vertices05 : sliceAll w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0024_vertices_all : sliceLedger w150D6Packet0024Packet.geometry.vertices (fastVertexTest w150D6Packet0024Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_vertices01, w150D6Packet0024_vertices02, w150D6Packet0024_vertices03, w150D6Packet0024_vertices04, w150D6Packet0024_vertices05] <;> decide

theorem w150D6Packet0024_vertices_all_standard : sliceLedger w150D6Packet0024Packet.geometry.vertices (w150D6Packet0024Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0024_vertices_all

theorem w150D6Packet0024_planes01 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes02 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes03 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes04 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes05 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes06 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes07 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes08 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes09 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes10 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes11 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes12 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes13 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes14 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes15 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes16 : sliceAll w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0024_planes_all : sliceLedger w150D6Packet0024Packet.geometry.planes (fun G => G.check w150D6Packet0024Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_planes01, w150D6Packet0024_planes02, w150D6Packet0024_planes03, w150D6Packet0024_planes04, w150D6Packet0024_planes05, w150D6Packet0024_planes06, w150D6Packet0024_planes07, w150D6Packet0024_planes08, w150D6Packet0024_planes09, w150D6Packet0024_planes10, w150D6Packet0024_planes11, w150D6Packet0024_planes12, w150D6Packet0024_planes13, w150D6Packet0024_planes14, w150D6Packet0024_planes15, w150D6Packet0024_planes16] <;> decide

theorem w150D6Packet0024_pairs01 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs02 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs03 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs04 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs05 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs06 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs07 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs08 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs09 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs10 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs11 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs12 : sliceAll (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0024_pairs_all : sliceLedger (List.range w150D6Packet0024Packet.geometry.faces.length) w150D6Packet0024Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_pairs01, w150D6Packet0024_pairs02, w150D6Packet0024_pairs03, w150D6Packet0024_pairs04, w150D6Packet0024_pairs05, w150D6Packet0024_pairs06, w150D6Packet0024_pairs07, w150D6Packet0024_pairs08, w150D6Packet0024_pairs09, w150D6Packet0024_pairs10, w150D6Packet0024_pairs11, w150D6Packet0024_pairs12] <;> decide

theorem w150D6Packet0024_volumes01 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes02 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes03 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes04 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes05 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes06 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes07 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes08 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes09 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes10 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes11 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes12 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes13 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes14 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes15 : sliceAll (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0024_volumes_all : sliceLedger (List.finRange w150D6Packet0024Packet.masses.length) (w150D6Packet0024Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0024_volumes01, w150D6Packet0024_volumes02, w150D6Packet0024_volumes03, w150D6Packet0024_volumes04, w150D6Packet0024_volumes05, w150D6Packet0024_volumes06, w150D6Packet0024_volumes07, w150D6Packet0024_volumes08, w150D6Packet0024_volumes09, w150D6Packet0024_volumes10, w150D6Packet0024_volumes11, w150D6Packet0024_volumes12, w150D6Packet0024_volumes13, w150D6Packet0024_volumes14, w150D6Packet0024_volumes15] <;> decide

def w150D6Packet0024 : List (ChamberPacket 5) := [w150D6Packet0024Packet]

theorem w150D6Packet0024_checked : w150D6Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0024_misc w150D6Packet0024_vertices_all_standard w150D6Packet0024_planes_all w150D6Packet0024_pairs_all w150D6Packet0024_volumes_all, rfl⟩

theorem w150D6Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0024) 32651735040000000000000 375898060800 = true := by decide +kernel


end Goldbach.DS7.Finite
