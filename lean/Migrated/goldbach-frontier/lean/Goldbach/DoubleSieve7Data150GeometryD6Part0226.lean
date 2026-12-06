import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0226Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10268, 10332, 12276, 12340, 13296, 13488], 20⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 8, 6, 5], ![0, 1, 2, 8, 9, 6], ![0, 1, 10, 11, 7, 8], ![0, 1, 10, 11, 12, 8], ![0, 1, 10, 2, 7, 8], ![0, 1, 10, 2, 8, 9], ![0, 1, 10, 12, 8, 9], ![0, 1, 10, 12, 13, 9], ![0, 1, 14, 8, 6, 5], ![0, 1, 14, 8, 9, 6], ![0, 1, 14, 12, 8, 9], ![0, 1, 14, 12, 13, 9], ![0, 15, 1, 3, 4, 5], ![0, 15, 1, 3, 6, 5], ![0, 15, 1, 14, 6, 5], ![0, 15, 16, 14, 6, 5], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 4, 5], ![0, 17, 2, 7, 8, 5], ![0, 17, 2, 8, 6, 5], ![0, 17, 2, 8, 9, 6], ![0, 17, 18, 8, 6, 5], ![0, 17, 18, 8, 9, 6], ![0, 17, 18, 16, 6, 5], ![0, 17, 15, 3, 4, 5], ![0, 17, 15, 3, 6, 5], ![0, 17, 15, 16, 6, 5], ![0, 19, 14, 8, 6, 5], ![0, 19, 14, 8, 9, 6], ![0, 19, 14, 12, 8, 9], ![0, 19, 14, 12, 13, 9], ![0, 19, 18, 8, 6, 5], ![0, 19, 18, 8, 9, 6], ![0, 19, 18, 16, 6, 5], ![0, 19, 16, 14, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [0, 16, 20, 29], [1, 17, 21, 30]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨138, 0⟩, ⟨230, 0⟩, ⟨135, 0⟩, ⟨227, 0⟩, ⟨184, 0⟩], ⟨534792, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 32, 33], [6, 7, 8, 9, 10, 11, 14, 15, 34, 35]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨48, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨136296, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨75, 0⟩, ⟨45, 0⟩, ⟨73, 0⟩, ⟨60, 0⟩], ⟨174360, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨141, 0⟩, ⟨235, 0⟩, ⟨180, 0⟩, ⟨188, 0⟩, ⟨188, 0⟩], ⟨545184, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨552, 0⟩, ⟨920, 0⟩, ⟨669, 0⟩, ⟨779, 0⟩, ⟨736, 0⟩], ⟨2139168, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨37, 0⟩, ⟨39, 0⟩], ⟨112872, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 5280⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨43, 0⟩], ⟨124584, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨43, 0⟩], ⟨124584, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [12, 32], [13, 33]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [14, 34], [15, 35]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨0, 46⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [16, 17, 29, 30], [18, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 60⟩], ⟨0, 142980⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 8292⟩⟩, [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 46⟩], ⟨0, 34320⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 36, 37], [28, 29, 30, 31, 38]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨123924, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨117, 0⟩, ⟨0, 141⟩, ⟨0, 184⟩], ⟨0, 137280⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [26, 36], [27, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨46, 0⟩], ⟨34320, 0⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [36, 37, 38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 13, 13, 14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 13, 13, 14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [15, 16, 16, 14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [16, 16, 14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [17, 14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 14, 14, 14, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [18, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [19, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [0, 20, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [20, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [0, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [29, 30, 30, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [30, 30, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [31, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28], [32, 27, 33, 33, 33, 28, 28, 28, 28, 28, 28, 28, 28], [27, 33, 33, 33, 28, 28, 28, 28, 28, 28, 28, 28], [33, 33, 33, 28, 28, 28, 28, 28, 28, 28, 28], [0, 20, 28, 28, 28, 28, 28, 28, 28, 28], [20, 28, 28, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28, 28, 28], [18, 3, 3, 6, 6, 6, 5], [3, 3, 6, 6, 6, 5], [19, 6, 6, 6, 5], [6, 6, 6, 5], [32, 27, 34], [27, 34], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0325 w150MassD6Chunk0325_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0326 w150MassD6Chunk0326_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0327 w150MassD6Chunk0327_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901348455975827238148973611322933349367181002794808143181811794424661960195509468528640⟩

theorem w150D6Packet0226_misc : w150D6Packet0226Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0226_vertices01 : sliceAll w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0226_vertices02 : sliceAll w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0226_vertices03 : sliceAll w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0226_vertices04 : sliceAll w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0226_vertices05 : sliceAll w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0226_vertices_all : sliceLedger w150D6Packet0226Packet.geometry.vertices (fastVertexTest w150D6Packet0226Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0226_vertices01, w150D6Packet0226_vertices02, w150D6Packet0226_vertices03, w150D6Packet0226_vertices04, w150D6Packet0226_vertices05] <;> decide

theorem w150D6Packet0226_vertices_all_standard : sliceLedger w150D6Packet0226Packet.geometry.vertices (w150D6Packet0226Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0226_vertices_all

theorem w150D6Packet0226_planes01 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes02 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes03 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes04 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes05 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes06 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes07 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes08 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes09 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes10 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes11 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0226_planes12 : sliceAll w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0226_planes_all : sliceLedger w150D6Packet0226Packet.geometry.planes (fun G => G.check w150D6Packet0226Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0226_planes01, w150D6Packet0226_planes02, w150D6Packet0226_planes03, w150D6Packet0226_planes04, w150D6Packet0226_planes05, w150D6Packet0226_planes06, w150D6Packet0226_planes07, w150D6Packet0226_planes08, w150D6Packet0226_planes09, w150D6Packet0226_planes10, w150D6Packet0226_planes11, w150D6Packet0226_planes12] <;> decide

theorem w150D6Packet0226_pairs01 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs02 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs03 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs04 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs05 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs06 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs07 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs08 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs09 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs10 : sliceAll (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0226_pairs_all : sliceLedger (List.range w150D6Packet0226Packet.geometry.faces.length) w150D6Packet0226Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0226_pairs01, w150D6Packet0226_pairs02, w150D6Packet0226_pairs03, w150D6Packet0226_pairs04, w150D6Packet0226_pairs05, w150D6Packet0226_pairs06, w150D6Packet0226_pairs07, w150D6Packet0226_pairs08, w150D6Packet0226_pairs09, w150D6Packet0226_pairs10] <;> decide

theorem w150D6Packet0226_volumes01 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes02 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes03 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes04 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes05 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes06 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes07 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes08 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes09 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes10 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes11 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes12 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes13 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes14 : sliceAll (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0226_volumes_all : sliceLedger (List.finRange w150D6Packet0226Packet.masses.length) (w150D6Packet0226Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0226_volumes01, w150D6Packet0226_volumes02, w150D6Packet0226_volumes03, w150D6Packet0226_volumes04, w150D6Packet0226_volumes05, w150D6Packet0226_volumes06, w150D6Packet0226_volumes07, w150D6Packet0226_volumes08, w150D6Packet0226_volumes09, w150D6Packet0226_volumes10, w150D6Packet0226_volumes11, w150D6Packet0226_volumes12, w150D6Packet0226_volumes13, w150D6Packet0226_volumes14] <;> decide

def w150D6Packet0226 : List (ChamberPacket 5) := [w150D6Packet0226Packet]

theorem w150D6Packet0226_checked : w150D6Packet0226.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0226_misc w150D6Packet0226_vertices_all_standard w150D6Packet0226_planes_all w150D6Packet0226_pairs_all w150D6Packet0226_volumes_all, rfl⟩

theorem w150D6Packet0226_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0226) 32651735040000000000000 4264704000 = true := by decide +kernel


end Goldbach.DS7.Finite
