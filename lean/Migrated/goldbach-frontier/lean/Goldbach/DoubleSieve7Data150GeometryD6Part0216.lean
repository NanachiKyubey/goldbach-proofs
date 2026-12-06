import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part048
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0216Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9988, 11778, 12622, 13044, 14004, 14164], 21⟩, [⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 9, 4, 5], ![0, 13, 12, 9, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 15, 1, 12, 9, 10], ![0, 15, 1, 8, 9, 10], ![0, 15, 1, 8, 11, 10], ![0, 15, 13, 12, 9, 10], ![0, 16, 8, 6, 4, 5], ![0, 16, 8, 6, 7, 5], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 7, 5], ![0, 16, 8, 11, 10, 5], ![0, 16, 17, 11, 7, 5], ![0, 16, 17, 11, 10, 5], ![0, 16, 17, 15, 11, 10], ![0, 16, 17, 15, 13, 10], ![0, 16, 17, 13, 10, 5], ![0, 16, 17, 13, 14, 5], ![0, 16, 17, 15, 14, 18], ![0, 16, 17, 15, 13, 14], ![0, 16, 13, 9, 4, 5], ![0, 16, 13, 9, 10, 5], ![0, 16, 13, 14, 4, 5], ![0, 16, 15, 8, 9, 10], ![0, 16, 15, 8, 11, 10], ![0, 16, 15, 13, 9, 10]], [
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 17784⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨52128, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [0, 1, 2, 3, 4, 7, 20, 21, 24, 26], [5, 6, 8, 9, 10, 11, 22, 23, 25, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13, 14, 15, 30, 31, 34, 35, 36]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17, 18, 19, 28, 29, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17784⟩⟩, [1, 3, 20], [2, 4, 21]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨52128, 0⟩⟩, [3, 4, 20, 21], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11448⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨43992, 0⟩⟩, [5, 10, 22], [6, 11, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11448, 0⟩⟩, [5, 6, 22, 23], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨39, 0⟩], ⟨43992, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨52, 0⟩], ⟨122772, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 163956⟩⟩, [12, 13, 14, 30, 34, 35], [15, 31, 36]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [12, 13, 14, 15, 34, 35, 36], [16, 17, 18, 19, 37, 38, 39]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩], ⟨122772, 0⟩⟩, [13, 34], [14, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨12, 0⟩], ⟨8064, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 58⟩], ⟨0, 139404⟩⟩, [16, 17, 18, 28, 37, 38], [19, 29, 39]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 46⟩], ⟨0, 131340⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨8064, 0⟩⟩, [17, 37], [18, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 26484⟩⟩, [26, 27], [32, 33]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 46⟩], ⟨0, 40404⟩⟩, [26, 27, 28, 29, 30, 31, 32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨46, 0⟩, ⟨44, 0⟩, ⟨45, 0⟩, ⟨46, 0⟩], ⟨131340, 0⟩⟩, [26, 27, 28, 29, 30, 31, 32, 33], [37, 38, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩], ⟨0, 131340⟩⟩, [28, 29], [32, 33]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩, ⟨92, 0⟩], ⟨363108, 0⟩⟩, [32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [6, 2, 2, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 2, 7, 7, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [9, 10, 10, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [10, 10, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [21, 21, 21, 21, 21, 21, 21, 21, 3, 3, 3, 4, 4, 4], [2, 4, 4, 3, 3, 22, 22, 23, 23, 23, 24, 24, 24], [4, 4, 3, 3, 22, 22, 23, 23, 23, 24, 24, 24], [18, 25, 25, 26, 26, 23, 23, 23, 24, 24, 24], [25, 25, 26, 26, 23, 23, 23, 24, 24, 24], [13, 27, 27, 23, 23, 23, 24, 24, 24], [27, 27, 23, 23, 23, 24, 24, 24], [28, 23, 23, 23, 24, 24, 24], [23, 23, 23, 24, 24, 24], [16, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [20, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0284 w150MassD6Chunk0284_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0285 w150MassD6Chunk0285_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901348455975827241599899440864049521674984845071010501728407415206769087467490855878656⟩

theorem w150D6Packet0216_misc : w150D6Packet0216Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0216_vertices01 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0216_vertices02 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0216_vertices03 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0216_vertices04 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0216_vertices05 : sliceAll w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0216_vertices_all : sliceLedger w150D6Packet0216Packet.geometry.vertices (fastVertexTest w150D6Packet0216Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_vertices01, w150D6Packet0216_vertices02, w150D6Packet0216_vertices03, w150D6Packet0216_vertices04, w150D6Packet0216_vertices05] <;> decide

theorem w150D6Packet0216_vertices_all_standard : sliceLedger w150D6Packet0216Packet.geometry.vertices (w150D6Packet0216Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0216_vertices_all

theorem w150D6Packet0216_planes01 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes02 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes03 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes04 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes05 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes06 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes07 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes08 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes09 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0216_planes10 : sliceAll w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0216_planes_all : sliceLedger w150D6Packet0216Packet.geometry.planes (fun G => G.check w150D6Packet0216Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_planes01, w150D6Packet0216_planes02, w150D6Packet0216_planes03, w150D6Packet0216_planes04, w150D6Packet0216_planes05, w150D6Packet0216_planes06, w150D6Packet0216_planes07, w150D6Packet0216_planes08, w150D6Packet0216_planes09, w150D6Packet0216_planes10] <;> decide

theorem w150D6Packet0216_pairs01 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs02 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs03 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs04 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs05 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs06 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs07 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs08 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs09 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs10 : sliceAll (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0216_pairs_all : sliceLedger (List.range w150D6Packet0216Packet.geometry.faces.length) w150D6Packet0216Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_pairs01, w150D6Packet0216_pairs02, w150D6Packet0216_pairs03, w150D6Packet0216_pairs04, w150D6Packet0216_pairs05, w150D6Packet0216_pairs06, w150D6Packet0216_pairs07, w150D6Packet0216_pairs08, w150D6Packet0216_pairs09, w150D6Packet0216_pairs10] <;> decide

theorem w150D6Packet0216_volumes01 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes02 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes03 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes04 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes05 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes06 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes07 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes08 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes09 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes10 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes11 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes12 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes13 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes14 : sliceAll (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0216_volumes_all : sliceLedger (List.finRange w150D6Packet0216Packet.masses.length) (w150D6Packet0216Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0216_volumes01, w150D6Packet0216_volumes02, w150D6Packet0216_volumes03, w150D6Packet0216_volumes04, w150D6Packet0216_volumes05, w150D6Packet0216_volumes06, w150D6Packet0216_volumes07, w150D6Packet0216_volumes08, w150D6Packet0216_volumes09, w150D6Packet0216_volumes10, w150D6Packet0216_volumes11, w150D6Packet0216_volumes12, w150D6Packet0216_volumes13, w150D6Packet0216_volumes14] <;> decide

def w150D6Packet0216 : List (ChamberPacket 5) := [w150D6Packet0216Packet]

theorem w150D6Packet0216_checked : w150D6Packet0216.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0216_misc w150D6Packet0216_vertices_all_standard w150D6Packet0216_planes_all w150D6Packet0216_pairs_all w150D6Packet0216_volumes_all, rfl⟩

theorem w150D6Packet0216_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0216) 32651735040000000000000 171250713600 = true := by decide +kernel


end Goldbach.DS7.Finite
