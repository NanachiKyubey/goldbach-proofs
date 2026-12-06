import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part091
import Goldbach.DoubleSieve7Data150MassD6Part092
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0328Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13172, 14108, 14204, 14984, 17532, 19600], 26⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 5, 7], ![0, 1, 10, 2, 8, 7], ![0, 1, 10, 2, 9, 7], ![0, 1, 10, 11, 2, 9], ![0, 1, 10, 11, 12, 9], ![0, 1, 11, 2, 3, 6], ![0, 1, 11, 2, 9, 6], ![0, 1, 11, 13, 3, 6], ![0, 1, 11, 13, 14, 6], ![0, 1, 11, 12, 9, 6], ![0, 1, 11, 12, 14, 6], ![0, 15, 1, 9, 6, 5], ![0, 15, 1, 9, 5, 7], ![0, 15, 1, 12, 9, 6], ![0, 15, 1, 12, 14, 6], ![0, 15, 1, 10, 9, 7], ![0, 15, 1, 10, 12, 9], ![0, 15, 16, 1, 6, 5], ![0, 15, 16, 1, 14, 6], ![0, 15, 16, 17, 1, 5], ![0, 15, 17, 1, 5, 7], ![0, 15, 17, 1, 10, 7], ![0, 15, 17, 18, 10, 7], ![0, 19, 1, 4, 5, 7], ![0, 19, 1, 4, 8, 7], ![0, 19, 1, 10, 8, 7], ![0, 19, 20, 10, 8, 7], ![0, 19, 20, 18, 10, 7], ![0, 19, 17, 1, 5, 7], ![0, 19, 17, 1, 10, 7], ![0, 19, 17, 18, 10, 7], ![0, 21, 1, 3, 4, 5], ![0, 21, 1, 3, 6, 5], ![0, 21, 1, 13, 3, 6], ![0, 21, 1, 13, 14, 6], ![0, 21, 19, 1, 4, 5], ![0, 21, 19, 17, 1, 5], ![0, 21, 16, 1, 6, 5], ![0, 21, 16, 1, 14, 6], ![0, 21, 16, 17, 1, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 36], [1, 37]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨48, 0⟩], ⟨27984, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 3, 4, 5, 16, 17], [6, 7, 8, 9, 20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 2, 3, 4, 5, 16, 17, 22, 36, 37, 42], [10, 11, 12, 13, 14, 15, 18, 19, 23, 38, 39, 43]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨104364, 0⟩⟩, [2, 28], [3, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [2, 3, 6], [4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩], ⟨21900, 0⟩⟩, [4, 16], [5, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [6, 7, 20], [8, 9, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 28188⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 32⟩, ⟨720, 0⟩], ⟨400788, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 28188⟩⟩, [10, 11, 14, 18], [12, 13, 15, 19]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨645, 0⟩, ⟨0, 825⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 579636⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [12, 38], [13, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24840, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 69630⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 31128⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨28188, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 23, 42, 43], [24, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨15612, 0⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨35, 0⟩, ⟨0, 43⟩, ⟨0, 12⟩, ⟨66, 0⟩], ⟨31224, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨66, 0⟩], ⟨0, 12300⟩⟩, [25, 26], [27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨51912, 0⟩⟩, [28, 29, 33], [30, 34]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨90, 0⟩], ⟨0, 540⟩⟩, [28, 29, 30, 33, 34], [31, 32, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [28, 29, 30, 31, 40], [32, 33, 34, 35, 41]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 90⟩], ⟨0, 25686⟩⟩, [31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [36, 37, 38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [36, 37, 38, 39], [42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [40, 41], [42, 43, 44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 11, 11, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [17, 18, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [18, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 4, 4, 3, 3, 7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [4, 4, 3, 3, 7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [15, 22, 22, 7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [11, 7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [7, 7, 7, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [4, 23, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 26, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [26, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21], [8, 27, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30], [27, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30], [28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30], [29, 31, 31, 31, 30, 30, 30, 30, 30, 30, 30, 30, 30], [31, 31, 31, 30, 30, 30, 30, 30, 30, 30, 30, 30], [27, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30], [28, 30, 30, 30, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30, 30, 30, 30], [0, 4, 4, 32, 32, 33, 33, 33], [4, 4, 32, 32, 33, 33, 33], [17, 32, 32, 33, 33, 33], [32, 32, 33, 33, 33], [29, 34, 34, 34], [34, 34, 34], [4, 23], [23], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0545 w150MassD6Chunk0545_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0546 w150MassD6Chunk0546_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0547 w150MassD6Chunk0547_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0548 w150MassD6Chunk0548_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0549 w150MassD6Chunk0549_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660851465084627823978677857966278020379795793433214573661442633802532405665861730304⟩

theorem w150D6Packet0328_misc : w150D6Packet0328Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0328_vertices01 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices02 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices03 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices04 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices05 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices06 : sliceAll w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0328_vertices_all : sliceLedger w150D6Packet0328Packet.geometry.vertices (fastVertexTest w150D6Packet0328Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0328_vertices01, w150D6Packet0328_vertices02, w150D6Packet0328_vertices03, w150D6Packet0328_vertices04, w150D6Packet0328_vertices05, w150D6Packet0328_vertices06] <;> decide

theorem w150D6Packet0328_vertices_all_standard : sliceLedger w150D6Packet0328Packet.geometry.vertices (w150D6Packet0328Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0328_vertices_all

theorem w150D6Packet0328_planes01 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes02 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes03 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes04 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes05 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes06 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes07 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes08 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes09 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes10 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes11 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0328_planes12 : sliceAll w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0328_planes_all : sliceLedger w150D6Packet0328Packet.geometry.planes (fun G => G.check w150D6Packet0328Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0328_planes01, w150D6Packet0328_planes02, w150D6Packet0328_planes03, w150D6Packet0328_planes04, w150D6Packet0328_planes05, w150D6Packet0328_planes06, w150D6Packet0328_planes07, w150D6Packet0328_planes08, w150D6Packet0328_planes09, w150D6Packet0328_planes10, w150D6Packet0328_planes11, w150D6Packet0328_planes12] <;> decide

theorem w150D6Packet0328_pairs01 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs02 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs03 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs04 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs05 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs06 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs07 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs08 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs09 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs10 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs11 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs12 : sliceAll (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0328_pairs_all : sliceLedger (List.range w150D6Packet0328Packet.geometry.faces.length) w150D6Packet0328Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0328_pairs01, w150D6Packet0328_pairs02, w150D6Packet0328_pairs03, w150D6Packet0328_pairs04, w150D6Packet0328_pairs05, w150D6Packet0328_pairs06, w150D6Packet0328_pairs07, w150D6Packet0328_pairs08, w150D6Packet0328_pairs09, w150D6Packet0328_pairs10, w150D6Packet0328_pairs11, w150D6Packet0328_pairs12] <;> decide

theorem w150D6Packet0328_volumes01 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes02 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes03 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes04 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes05 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes06 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes07 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes08 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes09 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes10 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes11 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes12 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes13 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes14 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes15 : sliceAll (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0328_volumes_all : sliceLedger (List.finRange w150D6Packet0328Packet.masses.length) (w150D6Packet0328Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0328_volumes01, w150D6Packet0328_volumes02, w150D6Packet0328_volumes03, w150D6Packet0328_volumes04, w150D6Packet0328_volumes05, w150D6Packet0328_volumes06, w150D6Packet0328_volumes07, w150D6Packet0328_volumes08, w150D6Packet0328_volumes09, w150D6Packet0328_volumes10, w150D6Packet0328_volumes11, w150D6Packet0328_volumes12, w150D6Packet0328_volumes13, w150D6Packet0328_volumes14, w150D6Packet0328_volumes15] <;> decide

def w150D6Packet0328 : List (ChamberPacket 5) := [w150D6Packet0328Packet]

theorem w150D6Packet0328_checked : w150D6Packet0328.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0328_misc w150D6Packet0328_vertices_all_standard w150D6Packet0328_planes_all w150D6Packet0328_pairs_all w150D6Packet0328_volumes_all, rfl⟩

theorem w150D6Packet0328_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0328) 32651735040000000000000 16954022400 = true := by decide +kernel


end Goldbach.DS7.Finite
