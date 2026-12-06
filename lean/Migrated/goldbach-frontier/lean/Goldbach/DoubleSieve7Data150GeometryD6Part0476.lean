import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part135
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0476Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9890, 9950, 13624, 13950, 14030, 14156], 21⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 10, 3, 6], ![0, 1, 9, 10, 11, 6], ![0, 1, 9, 6, 5, 7], ![0, 1, 9, 6, 8, 7], ![0, 1, 9, 11, 6, 8], ![0, 1, 9, 11, 12, 8], ![0, 1, 9, 13, 8, 7], ![0, 1, 9, 13, 12, 8], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 3, 6, 5], ![0, 14, 2, 6, 5, 7], ![0, 14, 2, 6, 8, 7], ![0, 14, 15, 6, 5, 7], ![0, 14, 15, 6, 8, 7], ![0, 14, 15, 16, 5, 7], ![0, 14, 15, 2, 8, 7], ![0, 14, 15, 17, 2, 7], ![0, 14, 15, 17, 16, 7], ![0, 18, 9, 6, 5, 7], ![0, 18, 9, 6, 8, 7], ![0, 18, 9, 11, 6, 8], ![0, 18, 9, 11, 12, 8], ![0, 18, 9, 13, 8, 7], ![0, 18, 9, 13, 12, 8], ![0, 18, 19, 11, 6, 8], ![0, 18, 19, 11, 12, 8], ![0, 18, 19, 15, 6, 8], ![0, 18, 15, 6, 5, 7], ![0, 18, 15, 6, 8, 7], ![0, 18, 15, 16, 5, 7], ![0, 20, 1, 2, 8, 7], ![0, 20, 1, 13, 8, 7], ![0, 20, 1, 13, 12, 8], ![0, 20, 15, 2, 8, 7], ![0, 20, 15, 17, 2, 7], ![0, 20, 15, 17, 16, 7], ![0, 20, 18, 13, 8, 7], ![0, 20, 18, 13, 12, 8], ![0, 20, 18, 19, 12, 8], ![0, 20, 18, 19, 15, 8], ![0, 20, 18, 15, 8, 7], ![0, 20, 18, 15, 16, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [0, 14], [1, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 1, 14, 15], [2, 3, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2, 3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 39, 40, 41], [8, 9, 10, 11, 12, 13, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [2, 16], [3, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1596, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨5172, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨10, 0⟩], ⟨25044, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [8, 9, 12, 24, 25, 28, 37, 42], [10, 11, 13, 26, 27, 29, 38, 43]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨8796, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨684, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨3396, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨3396, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨3396, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [22, 40], [23, 41]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨16224, 0⟩⟩, [24, 33], [25, 34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [24, 25, 26, 30], [27, 28, 29, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2940, 0⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 13284⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [30, 31, 32, 44, 45], [33, 34, 35, 46, 47]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 9⟩, ⟨0, 8⟩], ⟨0, 37164⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [36, 37, 38, 42, 43, 44], [39, 40, 41, 45, 46, 47]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [36, 37, 38], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [39, 46], [40, 41, 47]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2256, 0⟩⟩, [42, 43], [44, 45]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 13, 14, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 13, 14, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 1, 1, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 19, 20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [23, 13, 13, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [13, 13, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [24, 28, 28, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [13, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [24, 26, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [23, 30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [3, 3, 31, 31, 31, 32, 32, 32, 32, 32, 32], [13, 31, 31, 31, 32, 32, 32, 32, 32, 32], [31, 31, 31, 32, 32, 32, 32, 32, 32], [33, 33, 3, 3, 3, 3, 3, 3], [22, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [13, 34, 34, 31, 31], [34, 34, 31, 31], [31, 29, 29], [29, 29], [33], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨72, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827010527474622429785321099013955085127606436672569344⟩

theorem w150D6Packet0476_misc : w150D6Packet0476Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0476_vertices01 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices02 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices03 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices04 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices05 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices06 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 20 1 = true := by
  decide +kernel

theorem w150D6Packet0476_vertices_all : sliceLedger w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_vertices01, w150D6Packet0476_vertices02, w150D6Packet0476_vertices03, w150D6Packet0476_vertices04, w150D6Packet0476_vertices05, w150D6Packet0476_vertices06] <;> decide

theorem w150D6Packet0476_vertices_all_standard : sliceLedger w150D6Packet0476Packet.geometry.vertices (w150D6Packet0476Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0476_vertices_all

theorem w150D6Packet0476_planes01 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes02 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes03 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes04 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes05 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes06 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes07 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes08 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes09 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes10 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes11 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0476_planes12 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0476_planes_all : sliceLedger w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_planes01, w150D6Packet0476_planes02, w150D6Packet0476_planes03, w150D6Packet0476_planes04, w150D6Packet0476_planes05, w150D6Packet0476_planes06, w150D6Packet0476_planes07, w150D6Packet0476_planes08, w150D6Packet0476_planes09, w150D6Packet0476_planes10, w150D6Packet0476_planes11, w150D6Packet0476_planes12] <;> decide

theorem w150D6Packet0476_pairs01 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs02 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs03 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs04 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs05 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs06 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs07 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs08 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs09 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs10 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs11 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 40 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs12 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 44 4 = true := by
  decide +kernel

theorem w150D6Packet0476_pairs_all : sliceLedger (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_pairs01, w150D6Packet0476_pairs02, w150D6Packet0476_pairs03, w150D6Packet0476_pairs04, w150D6Packet0476_pairs05, w150D6Packet0476_pairs06, w150D6Packet0476_pairs07, w150D6Packet0476_pairs08, w150D6Packet0476_pairs09, w150D6Packet0476_pairs10, w150D6Packet0476_pairs11, w150D6Packet0476_pairs12] <;> decide

theorem w150D6Packet0476_volumes01 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes02 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes03 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes04 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes05 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes06 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes07 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes08 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes09 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes10 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes11 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes12 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes13 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes14 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes15 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes16 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

theorem w150D6Packet0476_volumes_all : sliceLedger (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_volumes01, w150D6Packet0476_volumes02, w150D6Packet0476_volumes03, w150D6Packet0476_volumes04, w150D6Packet0476_volumes05, w150D6Packet0476_volumes06, w150D6Packet0476_volumes07, w150D6Packet0476_volumes08, w150D6Packet0476_volumes09, w150D6Packet0476_volumes10, w150D6Packet0476_volumes11, w150D6Packet0476_volumes12, w150D6Packet0476_volumes13, w150D6Packet0476_volumes14, w150D6Packet0476_volumes15, w150D6Packet0476_volumes16] <;> decide

def w150D6Packet0476 : List (ChamberPacket 5) := [w150D6Packet0476Packet]

theorem w150D6Packet0476_checked : w150D6Packet0476.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0476_misc w150D6Packet0476_vertices_all_standard w150D6Packet0476_planes_all w150D6Packet0476_pairs_all w150D6Packet0476_volumes_all, rfl⟩

theorem w150D6Packet0476_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0476) 32651735040000000000000 763660800 = true := by decide +kernel


end Goldbach.DS7.Finite
