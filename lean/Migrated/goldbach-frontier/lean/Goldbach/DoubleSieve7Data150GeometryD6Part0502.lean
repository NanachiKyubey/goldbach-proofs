import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part141
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0502Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9288, 9348, 13080, 13320, 13468, 13496], 20⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 2, 3, 11, 4], ![0, 10, 12, 3, 4, 5], ![0, 10, 12, 3, 6, 5], ![0, 10, 12, 3, 11, 4], ![0, 10, 12, 3, 13, 6], ![0, 14, 8, 3, 4, 5], ![0, 14, 8, 3, 6, 5], ![0, 14, 8, 9, 4, 5], ![0, 14, 12, 3, 4, 5], ![0, 14, 12, 3, 6, 5], ![0, 14, 12, 3, 11, 4], ![0, 14, 12, 3, 13, 6], ![0, 14, 15, 9, 4, 5], ![0, 14, 15, 12, 4, 5], ![0, 14, 15, 12, 11, 4], ![0, 14, 15, 16, 9, 5], ![0, 14, 15, 16, 12, 5], ![0, 14, 17, 8, 6, 5], ![0, 14, 17, 8, 9, 5], ![0, 14, 17, 12, 6, 5], ![0, 14, 17, 12, 13, 6], ![0, 14, 17, 16, 9, 5], ![0, 14, 17, 16, 12, 5], ![0, 14, 17, 8, 16, 9], ![0, 14, 17, 8, 18, 16], ![0, 17, 1, 7, 6, 5], ![0, 17, 1, 8, 6, 5], ![0, 17, 1, 8, 9, 5], ![0, 17, 10, 7, 6, 5], ![0, 17, 10, 12, 6, 5], ![0, 17, 10, 12, 13, 6], ![0, 17, 19, 1, 7, 5], ![0, 17, 19, 1, 9, 5], ![0, 17, 19, 10, 7, 5], ![0, 17, 19, 10, 12, 5], ![0, 17, 19, 16, 9, 5], ![0, 17, 19, 16, 12, 5], ![0, 17, 19, 1, 8, 9], ![0, 17, 19, 8, 16, 9], ![0, 17, 19, 8, 18, 16]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3, 14, 17, 19], [1, 4, 15, 18, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 13284⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5, 14, 15, 16], [6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3, 4, 5], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 8⟩], ⟨0, 15972⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10140, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨8796, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [10, 12], [11, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [10, 11], [13]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 5⟩, ⟨0, 18⟩], ⟨0, 31692⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 10128⟩⟩, [14, 15, 16, 26, 27, 40, 41, 42], [21, 22, 23, 24, 25, 30, 31, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨11508, 0⟩⟩, [14, 15, 16], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 5880⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7860, 0⟩⟩, [17, 18], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7188⟩⟩, [17, 18, 19, 20], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨7224, 0⟩⟩, [17, 18, 19, 20], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1308, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨1380, 0⟩⟩, [21], [24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7212, 0⟩⟩, [21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1308, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨12, 0⟩⟩, [22, 23, 28, 29, 37, 38, 39], [24, 25, 30, 31, 40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 10092⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 6⟩], ⟨0, 10164⟩⟩, [26, 27, 37], [28, 29, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨11508, 0⟩⟩, [26, 27], [32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨636, 0⟩⟩, [28, 38], [29, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3612, 0⟩⟩, [28, 29], [32, 33]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 12⟩], ⟨0, 20292⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7212, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩, ⟨12, 0⟩], ⟨22308, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 6⟩], ⟨0, 15996⟩⟩, [34], [35, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3624⟩⟩, [34, 35, 36], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 3588⟩⟩, [34, 35, 36], [40, 41, 42, 43, 44, 45]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [34, 35, 36], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 12⟩], ⟨0, 23172⟩⟩, [35], [36]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [37, 38, 39], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6528⟩⟩, [40, 42, 43], [41, 44, 45]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3600⟩⟩, [40, 41], [42, 43]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [40, 41, 42, 43, 44, 45], [46, 47, 48]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 672⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [46], [47, 48]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [47], [48]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [9, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [0, 16, 3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [16, 3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [3, 3, 3, 3, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 20, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [0, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [27, 28, 28, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [29, 26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 26, 26, 26, 26, 26, 26, 26, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [30, 31, 31, 17, 17, 32, 32, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [31, 31, 17, 17, 32, 32, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [33, 28, 28, 34, 34, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 34, 34, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [35, 36, 36, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [36, 36, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [37, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [42, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41], [31, 31, 28, 28, 28, 28, 28, 28, 43, 43, 43], [33, 28, 28, 28, 28, 28, 28, 43, 43, 43], [28, 28, 28, 28, 28, 28, 43, 43, 43], [44, 45, 45, 17, 17, 46, 46, 46], [45, 45, 17, 17, 46, 46, 46], [17, 44, 44, 46, 46, 46], [44, 44, 46, 46, 46], [47, 46, 46, 46], [46, 46, 46], [48, 48], [49], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨10, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581333823592175869131404492792877318804300638453760⟩

theorem w150D6Packet0502_misc : w150D6Packet0502Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0502_vertices01 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0502_vertices02 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0502_vertices03 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0502_vertices04 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0502_vertices05 : sliceAll w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0502_vertices_all : sliceLedger w150D6Packet0502Packet.geometry.vertices (fastVertexTest w150D6Packet0502Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_vertices01, w150D6Packet0502_vertices02, w150D6Packet0502_vertices03, w150D6Packet0502_vertices04, w150D6Packet0502_vertices05] <;> decide

theorem w150D6Packet0502_vertices_all_standard : sliceLedger w150D6Packet0502Packet.geometry.vertices (w150D6Packet0502Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0502_vertices_all

theorem w150D6Packet0502_planes01 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes02 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes03 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes04 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes05 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes06 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes07 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes08 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes09 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes10 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes11 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes12 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes13 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes14 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes15 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes16 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0502_planes17 : sliceAll w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 48 2 = true := by
  decide +kernel

theorem w150D6Packet0502_planes_all : sliceLedger w150D6Packet0502Packet.geometry.planes (fun G => G.check w150D6Packet0502Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_planes01, w150D6Packet0502_planes02, w150D6Packet0502_planes03, w150D6Packet0502_planes04, w150D6Packet0502_planes05, w150D6Packet0502_planes06, w150D6Packet0502_planes07, w150D6Packet0502_planes08, w150D6Packet0502_planes09, w150D6Packet0502_planes10, w150D6Packet0502_planes11, w150D6Packet0502_planes12, w150D6Packet0502_planes13, w150D6Packet0502_planes14, w150D6Packet0502_planes15, w150D6Packet0502_planes16, w150D6Packet0502_planes17] <;> decide

theorem w150D6Packet0502_pairs01 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs02 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs03 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs04 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs05 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs06 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs07 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs08 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs09 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs10 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs11 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs12 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs13 : sliceAll (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 48 1 = true := by
  decide +kernel

theorem w150D6Packet0502_pairs_all : sliceLedger (List.range w150D6Packet0502Packet.geometry.faces.length) w150D6Packet0502Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_pairs01, w150D6Packet0502_pairs02, w150D6Packet0502_pairs03, w150D6Packet0502_pairs04, w150D6Packet0502_pairs05, w150D6Packet0502_pairs06, w150D6Packet0502_pairs07, w150D6Packet0502_pairs08, w150D6Packet0502_pairs09, w150D6Packet0502_pairs10, w150D6Packet0502_pairs11, w150D6Packet0502_pairs12, w150D6Packet0502_pairs13] <;> decide

theorem w150D6Packet0502_volumes01 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes02 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes03 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes04 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes05 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes06 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes07 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes08 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes09 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes10 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes11 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes12 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes13 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes14 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes15 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes16 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes17 : sliceAll (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 1 = true := by
  decide +kernel

theorem w150D6Packet0502_volumes_all : sliceLedger (List.finRange w150D6Packet0502Packet.masses.length) (w150D6Packet0502Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0502_volumes01, w150D6Packet0502_volumes02, w150D6Packet0502_volumes03, w150D6Packet0502_volumes04, w150D6Packet0502_volumes05, w150D6Packet0502_volumes06, w150D6Packet0502_volumes07, w150D6Packet0502_volumes08, w150D6Packet0502_volumes09, w150D6Packet0502_volumes10, w150D6Packet0502_volumes11, w150D6Packet0502_volumes12, w150D6Packet0502_volumes13, w150D6Packet0502_volumes14, w150D6Packet0502_volumes15, w150D6Packet0502_volumes16, w150D6Packet0502_volumes17] <;> decide

def w150D6Packet0502 : List (ChamberPacket 5) := [w150D6Packet0502Packet]

theorem w150D6Packet0502_checked : w150D6Packet0502.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0502_misc w150D6Packet0502_vertices_all_standard w150D6Packet0502_planes_all w150D6Packet0502_pairs_all w150D6Packet0502_volumes_all, rfl⟩

theorem w150D6Packet0502_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0502) 32651735040000000000000 183859200 = true := by decide +kernel


end Goldbach.DS7.Finite
