import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part057
import Goldbach.DoubleSieve7Data150MassD6Part058
import Goldbach.DoubleSieve7Data150MassD6Part059
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0240Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10490, 11138, 12470, 13594, 14652, 16856], 22⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 8, 9, 10, 3], ![0, 1, 8, 11, 2, 3], ![0, 1, 8, 11, 10, 3], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 3, 5], ![0, 1, 12, 9, 10, 3], ![0, 2, 3, 4, 5, 13], ![0, 2, 3, 4, 14, 13], ![0, 2, 6, 7, 5, 13], ![0, 2, 6, 7, 15, 13], ![0, 2, 6, 4, 5, 13], ![0, 2, 6, 4, 14, 13], ![0, 2, 6, 16, 15, 13], ![0, 2, 6, 16, 14, 13], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 9, 3, 5], ![0, 17, 12, 9, 10, 3], ![0, 17, 3, 4, 5, 13], ![0, 17, 3, 4, 14, 13], ![0, 17, 18, 9, 3, 5], ![0, 17, 18, 9, 10, 3], ![0, 17, 18, 3, 5, 13], ![0, 17, 18, 19, 10, 3], ![0, 20, 8, 2, 3, 5], ![0, 20, 8, 2, 7, 5], ![0, 20, 8, 9, 3, 5], ![0, 20, 8, 9, 10, 3], ![0, 20, 8, 11, 2, 3], ![0, 20, 8, 11, 10, 3], ![0, 20, 2, 3, 5, 13], ![0, 20, 2, 7, 5, 13], ![0, 20, 2, 7, 15, 13], ![0, 20, 18, 9, 3, 5], ![0, 20, 18, 9, 10, 3], ![0, 20, 18, 3, 5, 13], ![0, 20, 18, 19, 10, 3], ![0, 20, 21, 11, 2, 3], ![0, 20, 21, 11, 10, 3], ![0, 20, 21, 19, 10, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 3, 12, 13, 29, 35], [1, 2, 4, 14, 15, 16, 17, 18, 19, 30, 36, 37]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 33, 35, 36, 37, 42], [5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 38, 39, 40, 41, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨0, 2328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [3, 4, 29, 30], [7, 8, 33, 34]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨0, 3840⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [5, 10, 21, 25, 31, 38], [6, 11, 22, 26, 32, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [5, 6, 31, 32], [7, 8, 33, 34]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [9, 20], [10, 11, 21, 22]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15288, 0⟩⟩, [12, 14, 15, 16], [13, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 39⟩], ⟨0, 1800⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨39, 0⟩], ⟨23832, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨6744, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨22776, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [20, 21, 22], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨11520, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [23, 24], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17604, 0⟩⟩, [25, 26, 38, 39], [27, 40]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [25, 26, 38, 39], [28, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [27, 40], [28, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27456, 0⟩⟩, [29, 30, 31, 32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨10308, 0⟩⟩, [29, 30, 31, 32, 33, 34], [38, 39, 40, 41]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [29, 30, 31, 32, 33, 34], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [35, 36, 37], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨7656, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [38, 39, 40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [42, 43], [44]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [9, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [9, 23, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [23, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [25, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [0, 2, 2, 7, 7, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [2, 2, 7, 7, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [9, 10, 10, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [10, 10, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [2, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [0, 0, 2, 2, 2, 2, 29, 29, 29], [30, 2, 2, 2, 2, 29, 29, 29], [2, 2, 2, 2, 29, 29, 29], [9, 23, 24, 31, 31, 31], [23, 24, 31, 31, 31], [25, 31, 31, 31], [31, 31, 31], [2, 32], [32], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240200421217467217281863925251138889324498518016⟩

theorem w150D6Packet0240_misc : w150D6Packet0240Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0240_vertices01 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices02 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices03 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices04 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices05 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices06 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0240_vertices_all : sliceLedger w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_vertices01, w150D6Packet0240_vertices02, w150D6Packet0240_vertices03, w150D6Packet0240_vertices04, w150D6Packet0240_vertices05, w150D6Packet0240_vertices06] <;> decide

theorem w150D6Packet0240_vertices_all_standard : sliceLedger w150D6Packet0240Packet.geometry.vertices (w150D6Packet0240Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0240_vertices_all

theorem w150D6Packet0240_planes01 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes02 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes03 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes04 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes05 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes06 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes07 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes08 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes09 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes10 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes11 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0240_planes_all : sliceLedger w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_planes01, w150D6Packet0240_planes02, w150D6Packet0240_planes03, w150D6Packet0240_planes04, w150D6Packet0240_planes05, w150D6Packet0240_planes06, w150D6Packet0240_planes07, w150D6Packet0240_planes08, w150D6Packet0240_planes09, w150D6Packet0240_planes10, w150D6Packet0240_planes11] <;> decide

theorem w150D6Packet0240_pairs01 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs02 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs03 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs04 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs05 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs06 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs07 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs08 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs09 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs10 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs11 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs12 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0240_pairs_all : sliceLedger (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_pairs01, w150D6Packet0240_pairs02, w150D6Packet0240_pairs03, w150D6Packet0240_pairs04, w150D6Packet0240_pairs05, w150D6Packet0240_pairs06, w150D6Packet0240_pairs07, w150D6Packet0240_pairs08, w150D6Packet0240_pairs09, w150D6Packet0240_pairs10, w150D6Packet0240_pairs11, w150D6Packet0240_pairs12] <;> decide

theorem w150D6Packet0240_volumes01 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes02 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes03 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes04 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes05 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes06 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes07 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes08 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes09 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes10 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes11 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes12 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes13 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes14 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes15 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0240_volumes_all : sliceLedger (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_volumes01, w150D6Packet0240_volumes02, w150D6Packet0240_volumes03, w150D6Packet0240_volumes04, w150D6Packet0240_volumes05, w150D6Packet0240_volumes06, w150D6Packet0240_volumes07, w150D6Packet0240_volumes08, w150D6Packet0240_volumes09, w150D6Packet0240_volumes10, w150D6Packet0240_volumes11, w150D6Packet0240_volumes12, w150D6Packet0240_volumes13, w150D6Packet0240_volumes14, w150D6Packet0240_volumes15] <;> decide

def w150D6Packet0240 : List (ChamberPacket 5) := [w150D6Packet0240Packet]

theorem w150D6Packet0240_checked : w150D6Packet0240.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0240_misc w150D6Packet0240_vertices_all_standard w150D6Packet0240_planes_all w150D6Packet0240_pairs_all w150D6Packet0240_volumes_all, rfl⟩

theorem w150D6Packet0240_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0240) 32651735040000000000000 995354438400 = true := by decide +kernel


end Goldbach.DS7.Finite
