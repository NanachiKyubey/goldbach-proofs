import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part060
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0244Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11124, 11964, 12108, 12696, 14652, 16656], 22⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 3, 6], ![0, 1, 10, 11, 12, 6], ![0, 1, 13, 2, 3, 6], ![0, 1, 13, 2, 9, 6], ![0, 1, 13, 11, 3, 6], ![0, 1, 13, 11, 12, 6], ![0, 1, 13, 14, 9, 6], ![0, 1, 13, 14, 12, 6], ![0, 15, 1, 9, 6, 5], ![0, 15, 1, 9, 8, 5], ![0, 15, 1, 10, 6, 5], ![0, 15, 1, 10, 12, 6], ![0, 15, 1, 14, 9, 6], ![0, 15, 1, 14, 12, 6], ![0, 15, 16, 10, 6, 5], ![0, 15, 16, 10, 12, 6], ![0, 15, 16, 17, 10, 5], ![0, 15, 18, 1, 8, 5], ![0, 15, 18, 1, 10, 5], ![0, 15, 18, 17, 10, 5], ![0, 19, 10, 3, 4, 5], ![0, 19, 10, 3, 6, 5], ![0, 19, 10, 11, 3, 6], ![0, 19, 10, 11, 12, 6], ![0, 19, 20, 10, 4, 5], ![0, 19, 20, 17, 10, 5], ![0, 19, 16, 10, 6, 5], ![0, 19, 16, 10, 12, 6], ![0, 19, 16, 17, 10, 5], ![0, 21, 1, 7, 4, 5], ![0, 21, 1, 7, 8, 5], ![0, 21, 1, 10, 4, 5], ![0, 21, 20, 10, 4, 5], ![0, 21, 20, 17, 10, 5], ![0, 21, 18, 1, 8, 5], ![0, 21, 18, 1, 10, 5], ![0, 21, 18, 17, 10, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 43236⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 46788⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 14, 16, 17, 20, 25, 37, 38, 42], [6, 7, 8, 9, 12, 13, 15, 18, 19, 21, 26, 39, 43]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 2, 3, 4, 5, 16, 17], [10, 11, 12, 13, 14, 15, 20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 37, 38, 39, 42, 43], [22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2, 37], [3, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 36132⟩⟩, [4, 16], [5, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨1176, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30192, 0⟩⟩, [6, 7, 18], [8, 9, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [6, 7, 8, 9, 18, 19], [10, 11, 12, 13, 14, 15, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [8, 12, 30], [9, 13, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 13908⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17916⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 13248⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27402⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [22, 28, 29, 34], [23, 30, 31, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 23, 34, 35], [24, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 13956⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [28, 29, 30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [28, 29, 30, 31], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35, 36], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [32, 37, 38, 39, 40], [33, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 102⟩⟩, [40, 41], [42, 43, 44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [15, 3, 3, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 17, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [17, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 4, 4, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 3, 4, 4, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [12, 13, 13, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [13, 13, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [21, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 6, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [6, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [24, 21, 21, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [21, 21, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [14, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [28, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27], [21, 22, 27, 27, 27, 27, 27, 27, 27, 27], [22, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27], [8, 3, 6, 6, 28, 28, 28], [3, 6, 6, 28, 28, 28], [6, 6, 28, 28, 28], [28, 30, 30, 30], [30, 30, 30], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573446823687130763355963796010341207801895845888⟩

theorem w150D6Packet0244_misc : w150D6Packet0244Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0244_vertices01 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices02 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices03 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices04 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices05 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices06 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0244_vertices_all : sliceLedger w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_vertices01, w150D6Packet0244_vertices02, w150D6Packet0244_vertices03, w150D6Packet0244_vertices04, w150D6Packet0244_vertices05, w150D6Packet0244_vertices06] <;> decide

theorem w150D6Packet0244_vertices_all_standard : sliceLedger w150D6Packet0244Packet.geometry.vertices (w150D6Packet0244Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0244_vertices_all

theorem w150D6Packet0244_planes01 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes02 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes03 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes04 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes05 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes06 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes07 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes08 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes09 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes10 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0244_planes11 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0244_planes_all : sliceLedger w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_planes01, w150D6Packet0244_planes02, w150D6Packet0244_planes03, w150D6Packet0244_planes04, w150D6Packet0244_planes05, w150D6Packet0244_planes06, w150D6Packet0244_planes07, w150D6Packet0244_planes08, w150D6Packet0244_planes09, w150D6Packet0244_planes10, w150D6Packet0244_planes11] <;> decide

theorem w150D6Packet0244_pairs01 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs02 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs03 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs04 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs05 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs06 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs07 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs08 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs09 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs10 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs11 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs12 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0244_pairs_all : sliceLedger (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_pairs01, w150D6Packet0244_pairs02, w150D6Packet0244_pairs03, w150D6Packet0244_pairs04, w150D6Packet0244_pairs05, w150D6Packet0244_pairs06, w150D6Packet0244_pairs07, w150D6Packet0244_pairs08, w150D6Packet0244_pairs09, w150D6Packet0244_pairs10, w150D6Packet0244_pairs11, w150D6Packet0244_pairs12] <;> decide

theorem w150D6Packet0244_volumes01 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes02 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes03 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes04 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes05 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes06 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes07 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes08 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes09 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes10 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes11 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes12 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes13 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes14 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes15 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0244_volumes_all : sliceLedger (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_volumes01, w150D6Packet0244_volumes02, w150D6Packet0244_volumes03, w150D6Packet0244_volumes04, w150D6Packet0244_volumes05, w150D6Packet0244_volumes06, w150D6Packet0244_volumes07, w150D6Packet0244_volumes08, w150D6Packet0244_volumes09, w150D6Packet0244_volumes10, w150D6Packet0244_volumes11, w150D6Packet0244_volumes12, w150D6Packet0244_volumes13, w150D6Packet0244_volumes14, w150D6Packet0244_volumes15] <;> decide

def w150D6Packet0244 : List (ChamberPacket 5) := [w150D6Packet0244Packet]

theorem w150D6Packet0244_checked : w150D6Packet0244.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0244_misc w150D6Packet0244_vertices_all_standard w150D6Packet0244_planes_all w150D6Packet0244_pairs_all w150D6Packet0244_volumes_all, rfl⟩

theorem w150D6Packet0244_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0244) 32651735040000000000000 149028595200 = true := by decide +kernel


end Goldbach.DS7.Finite
