import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part109
import Goldbach.DoubleSieve7Data150MassD6Part110
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0368Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10398, 11348, 11428, 13264, 14828, 17934], 22⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 2, 9, 3, 6], ![0, 1, 2, 9, 7, 6], ![0, 1, 10, 2, 4, 5], ![0, 1, 10, 2, 8, 5], ![0, 1, 10, 11, 2, 4], ![0, 1, 10, 11, 12, 4], ![0, 1, 11, 2, 3, 4], ![0, 1, 11, 2, 9, 3], ![0, 1, 11, 13, 3, 4], ![0, 1, 11, 13, 12, 4], ![0, 1, 11, 14, 9, 3], ![0, 1, 11, 14, 13, 3], ![0, 15, 1, 3, 4, 5], ![0, 15, 1, 3, 6, 5], ![0, 15, 1, 10, 4, 5], ![0, 15, 1, 10, 12, 4], ![0, 15, 1, 13, 3, 4], ![0, 15, 1, 13, 12, 4], ![0, 15, 16, 10, 4, 5], ![0, 15, 16, 10, 12, 4], ![0, 15, 16, 17, 10, 5], ![0, 15, 18, 1, 6, 5], ![0, 15, 18, 1, 10, 5], ![0, 15, 18, 17, 10, 5], ![0, 19, 1, 7, 8, 5], ![0, 19, 1, 7, 6, 5], ![0, 19, 1, 10, 8, 5], ![0, 19, 20, 10, 8, 5], ![0, 19, 20, 17, 10, 5], ![0, 19, 18, 1, 6, 5], ![0, 19, 18, 1, 10, 5], ![0, 19, 18, 17, 10, 5], ![0, 21, 1, 9, 3, 6], ![0, 21, 1, 9, 7, 6], ![0, 21, 1, 14, 9, 3], ![0, 21, 1, 14, 13, 3], ![0, 21, 19, 1, 7, 6], ![0, 21, 19, 18, 1, 6], ![0, 21, 15, 1, 3, 6], ![0, 21, 15, 1, 13, 3], ![0, 21, 15, 18, 1, 6]], [
      ⟨⟨![⟨0, 188⟩, ⟨0, 851⟩, ⟨0, 0⟩, ⟨0, 867⟩, ⟨0, 2193⟩], ⟨0, 2528472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 111000⟩⟩, [0, 1, 6], [2, 3, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 36300⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 2, 3, 4, 5, 16, 17, 36, 37, 42], [10, 11, 12, 13, 14, 15, 20, 21, 38, 39, 43]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 96⟩], ⟨0, 43056⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 48⟩], ⟨0, 32700⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [4, 36], [5, 37]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 28188⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨3648, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 506556⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨154, 0⟩, ⟨765, 0⟩, ⟨0, 765⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 424476⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 28188⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨60024, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 30012⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1824, 0⟩⟩, [14, 38], [15, 39]⟩,
      ⟨⟨![⟨0, 196⟩, ⟨0, 911⟩, ⟨0, 86⟩, ⟨0, 1021⟩, ⟨0, 2451⟩], ⟨0, 2874744⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩, ⟨114, 0⟩], ⟨85176, 0⟩⟩, [16, 17, 20, 25], [18, 19, 21, 26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨114, 0⟩], ⟨23796, 0⟩⟩, [16, 17, 18, 19, 20, 21, 25, 26], [22, 23, 24, 27]⟩,
      ⟨⟨![⟨0, 144⟩, ⟨0, 144⟩, ⟨0, 749⟩, ⟨0, 969⟩, ⟨0, 969⟩], ⟨0, 1767456⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 200568⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 57⟩], ⟨0, 42588⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨288, 0⟩, ⟨2653, 0⟩, ⟨0, 867⟩, ⟨1938, 0⟩, ⟨1938, 0⟩], ⟨3534912, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 12⟩, ⟨153, 0⟩, ⟨175, 0⟩, ⟨0, 342⟩], ⟨0, 46836⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [22, 23], [24]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 408⟩, ⟨0, 2223⟩], ⟨0, 2029212⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 48432⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨71688, 0⟩⟩, [28, 29, 33], [30, 34]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨102, 0⟩], ⟨14772, 0⟩⟩, [28, 29, 30, 33, 34], [31, 32, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [28, 29, 30, 31, 40], [32, 33, 34, 35, 41]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 35844⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨102, 0⟩, ⟨0, 204⟩], ⟨0, 6288⟩⟩, [31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [36, 37, 38, 39], [40, 41]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [36, 37, 38, 39], [42, 43, 44]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨42960, 0⟩⟩, [40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [42, 43], [44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 11, 11, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [15, 15, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [17, 18, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [18, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [20, 21, 21, 4, 4, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [21, 21, 4, 4, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [26, 27, 27, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [27, 27, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [28, 29, 30, 30, 30, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [29, 30, 30, 30, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [30, 30, 30, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [21, 22, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [22, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25], [31, 32, 33, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35], [32, 33, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35], [33, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35], [34, 36, 36, 36, 35, 35, 35, 35, 35, 35, 35, 35, 35], [36, 36, 36, 35, 35, 35, 35, 35, 35, 35, 35, 35], [32, 33, 35, 35, 35, 35, 35, 35, 35, 35, 35], [33, 35, 35, 35, 35, 35, 35, 35, 35, 35], [35, 35, 35, 35, 35, 35, 35, 35, 35], [10, 4, 4, 37, 37, 38, 38, 38], [4, 4, 37, 37, 38, 38, 38], [19, 37, 37, 38, 38, 38], [37, 37, 38, 38, 38], [34, 39, 39, 39], [39, 39, 39], [4, 40], [40], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0654 w150MassD6Chunk0654_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0655 w150MassD6Chunk0655_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0656 w150MassD6Chunk0656_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0657 w150MassD6Chunk0657_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0657 w150MassD6Chunk0657_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0657 w150MassD6Chunk0657_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0657 w150MassD6Chunk0657_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0657 w150MassD6Chunk0657_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0658 w150MassD6Chunk0658_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660614322885869807150437051376640176211266068259527010195575930305627319852244926464⟩

theorem w150D6Packet0368_misc : w150D6Packet0368Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0368_vertices01 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices02 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices03 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices04 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices05 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices06 : sliceAll w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0368_vertices_all : sliceLedger w150D6Packet0368Packet.geometry.vertices (fastVertexTest w150D6Packet0368Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0368_vertices01, w150D6Packet0368_vertices02, w150D6Packet0368_vertices03, w150D6Packet0368_vertices04, w150D6Packet0368_vertices05, w150D6Packet0368_vertices06] <;> decide

theorem w150D6Packet0368_vertices_all_standard : sliceLedger w150D6Packet0368Packet.geometry.vertices (w150D6Packet0368Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0368_vertices_all

theorem w150D6Packet0368_planes01 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes02 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes03 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes04 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes05 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes06 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes07 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes08 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes09 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes10 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes11 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes12 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes13 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0368_planes14 : sliceAll w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 39 2 = true := by
  decide +kernel

theorem w150D6Packet0368_planes_all : sliceLedger w150D6Packet0368Packet.geometry.planes (fun G => G.check w150D6Packet0368Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0368_planes01, w150D6Packet0368_planes02, w150D6Packet0368_planes03, w150D6Packet0368_planes04, w150D6Packet0368_planes05, w150D6Packet0368_planes06, w150D6Packet0368_planes07, w150D6Packet0368_planes08, w150D6Packet0368_planes09, w150D6Packet0368_planes10, w150D6Packet0368_planes11, w150D6Packet0368_planes12, w150D6Packet0368_planes13, w150D6Packet0368_planes14] <;> decide

theorem w150D6Packet0368_pairs01 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs02 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs03 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs04 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs05 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs06 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs07 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs08 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs09 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs10 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs11 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs12 : sliceAll (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 44 1 = true := by
  decide +kernel

theorem w150D6Packet0368_pairs_all : sliceLedger (List.range w150D6Packet0368Packet.geometry.faces.length) w150D6Packet0368Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0368_pairs01, w150D6Packet0368_pairs02, w150D6Packet0368_pairs03, w150D6Packet0368_pairs04, w150D6Packet0368_pairs05, w150D6Packet0368_pairs06, w150D6Packet0368_pairs07, w150D6Packet0368_pairs08, w150D6Packet0368_pairs09, w150D6Packet0368_pairs10, w150D6Packet0368_pairs11, w150D6Packet0368_pairs12] <;> decide

theorem w150D6Packet0368_volumes01 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes02 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes03 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes04 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes05 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes06 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes07 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes08 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes09 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes10 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes11 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes12 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes13 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes14 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes15 : sliceAll (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0368_volumes_all : sliceLedger (List.finRange w150D6Packet0368Packet.masses.length) (w150D6Packet0368Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0368_volumes01, w150D6Packet0368_volumes02, w150D6Packet0368_volumes03, w150D6Packet0368_volumes04, w150D6Packet0368_volumes05, w150D6Packet0368_volumes06, w150D6Packet0368_volumes07, w150D6Packet0368_volumes08, w150D6Packet0368_volumes09, w150D6Packet0368_volumes10, w150D6Packet0368_volumes11, w150D6Packet0368_volumes12, w150D6Packet0368_volumes13, w150D6Packet0368_volumes14, w150D6Packet0368_volumes15] <;> decide

def w150D6Packet0368 : List (ChamberPacket 5) := [w150D6Packet0368Packet]

theorem w150D6Packet0368_checked : w150D6Packet0368.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0368_misc w150D6Packet0368_vertices_all_standard w150D6Packet0368_planes_all w150D6Packet0368_pairs_all w150D6Packet0368_volumes_all, rfl⟩

theorem w150D6Packet0368_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0368) 32651735040000000000000 28173657600 = true := by decide +kernel


end Goldbach.DS7.Finite
