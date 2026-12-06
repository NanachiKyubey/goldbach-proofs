import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0230Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11176, 11240, 11368, 11432, 13296, 13488], 20⟩, [⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 11, 9, 10], ![0, 1, 3, 11, 12, 9], ![0, 1, 3, 6, 4, 9], ![0, 1, 3, 6, 12, 9], ![0, 1, 7, 13, 11, 12], ![0, 1, 7, 13, 14, 12], ![0, 1, 7, 3, 11, 12], ![0, 1, 7, 3, 6, 12], ![0, 1, 7, 8, 14, 12], ![0, 1, 7, 8, 6, 12], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 4, 9, 10], ![0, 15, 1, 4, 5, 10], ![0, 15, 16, 2, 4, 5], ![0, 17, 3, 4, 9, 10], ![0, 17, 3, 4, 5, 10], ![0, 17, 3, 11, 9, 10], ![0, 17, 3, 11, 12, 9], ![0, 17, 3, 6, 4, 9], ![0, 17, 3, 6, 12, 9], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 4], ![0, 17, 18, 16, 4, 5], ![0, 17, 15, 4, 9, 10], ![0, 17, 15, 4, 5, 10], ![0, 17, 15, 16, 4, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 3, 6], ![0, 19, 2, 7, 8, 6], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 3, 6, 4], ![0, 19, 18, 16, 4, 5], ![0, 19, 16, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 4, 5, 6, 32], [1, 7, 8, 9, 33]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1, 4, 5, 6, 7, 8, 9, 32, 33], [2, 3, 10, 11, 12, 13, 14, 15, 34, 35]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [2, 10, 12, 13, 34], [3, 11, 14, 15, 35]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩], ⟨0, 2508⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨2508, 0⟩⟩, [4, 5, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [6, 7, 22, 23], [8, 9, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 10596⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 9480⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 8328⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2472⟩⟩, [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [17, 29], [18, 30]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 9⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨7356, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 7356⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [20, 21, 22, 26, 36], [23, 24, 25, 27, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 36, 37], [28, 29, 30, 31, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 2028⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [36, 37, 38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [0, 10, 10, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 11, 11, 12, 12, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 12, 12, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [13, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [14, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [21, 10, 10, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [10, 10, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [20, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [21, 23, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [23, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [18, 26, 24, 24, 24, 24, 24, 24, 24, 24], [26, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24], [0, 1, 1, 5, 5, 5, 4], [1, 1, 5, 5, 5, 4], [7, 5, 5, 5, 4], [5, 5, 5, 4], [21, 23, 27], [23, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨19, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430631335550229439863356615182899392408822218752⟩

theorem w150D6Packet0230_misc : w150D6Packet0230Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0230_vertices01 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0230_vertices02 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0230_vertices03 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0230_vertices04 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0230_vertices05 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0230_vertices_all : sliceLedger w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_vertices01, w150D6Packet0230_vertices02, w150D6Packet0230_vertices03, w150D6Packet0230_vertices04, w150D6Packet0230_vertices05] <;> decide

theorem w150D6Packet0230_vertices_all_standard : sliceLedger w150D6Packet0230Packet.geometry.vertices (w150D6Packet0230Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0230_vertices_all

theorem w150D6Packet0230_planes01 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes02 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes03 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes04 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes05 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes06 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes07 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes08 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes09 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0230_planes10 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0230_planes_all : sliceLedger w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_planes01, w150D6Packet0230_planes02, w150D6Packet0230_planes03, w150D6Packet0230_planes04, w150D6Packet0230_planes05, w150D6Packet0230_planes06, w150D6Packet0230_planes07, w150D6Packet0230_planes08, w150D6Packet0230_planes09, w150D6Packet0230_planes10] <;> decide

theorem w150D6Packet0230_pairs01 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs02 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs03 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs04 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs05 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs06 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs07 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs08 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs09 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs10 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0230_pairs_all : sliceLedger (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_pairs01, w150D6Packet0230_pairs02, w150D6Packet0230_pairs03, w150D6Packet0230_pairs04, w150D6Packet0230_pairs05, w150D6Packet0230_pairs06, w150D6Packet0230_pairs07, w150D6Packet0230_pairs08, w150D6Packet0230_pairs09, w150D6Packet0230_pairs10] <;> decide

theorem w150D6Packet0230_volumes01 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes02 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes03 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes04 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes05 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes06 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes07 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes08 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes09 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes10 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes11 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes12 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes13 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes14 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0230_volumes_all : sliceLedger (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_volumes01, w150D6Packet0230_volumes02, w150D6Packet0230_volumes03, w150D6Packet0230_volumes04, w150D6Packet0230_volumes05, w150D6Packet0230_volumes06, w150D6Packet0230_volumes07, w150D6Packet0230_volumes08, w150D6Packet0230_volumes09, w150D6Packet0230_volumes10, w150D6Packet0230_volumes11, w150D6Packet0230_volumes12, w150D6Packet0230_volumes13, w150D6Packet0230_volumes14] <;> decide

def w150D6Packet0230 : List (ChamberPacket 5) := [w150D6Packet0230Packet]

theorem w150D6Packet0230_checked : w150D6Packet0230.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0230_misc w150D6Packet0230_vertices_all_standard w150D6Packet0230_planes_all w150D6Packet0230_pairs_all w150D6Packet0230_volumes_all, rfl⟩

theorem w150D6Packet0230_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0230) 32651735040000000000000 243648000 = true := by decide +kernel


end Goldbach.DS7.Finite
