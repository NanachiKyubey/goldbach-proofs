import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part013
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0112 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10290, 12230, 13320, 13712, 22448], 20⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 3, 4], ![0, 9, 12, 11, 4], ![0, 9, 12, 11, 13], ![0, 9, 10, 11, 13], ![0, 9, 10, 14, 13], ![0, 12, 3, 6, 4], ![0, 12, 3, 7, 6], ![0, 12, 15, 6, 4], ![0, 12, 15, 11, 4], ![0, 12, 15, 11, 13], ![0, 12, 15, 16, 13], ![0, 12, 17, 7, 6], ![0, 12, 17, 15, 6], ![0, 12, 17, 15, 16], ![0, 18, 8, 5, 4], ![0, 18, 8, 6, 4], ![0, 18, 10, 5, 4], ![0, 18, 10, 11, 4], ![0, 18, 15, 6, 4], ![0, 18, 15, 11, 4], ![0, 18, 10, 11, 13], ![0, 18, 10, 14, 13], ![0, 18, 15, 11, 13], ![0, 18, 15, 16, 13], ![0, 18, 19, 14, 13], ![0, 18, 19, 16, 13]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [0, 1, 4, 24], [2, 3, 5, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨34380, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 82800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 16, 21], [8, 9, 11, 17, 18, 22, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 12⟩], ⟨0, 2172⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨114264, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 51336⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 13788⟩⟩, [8, 24, 25, 26], [9, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1812⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 15768⟩⟩, [8, 9, 24, 25, 26, 27, 28, 29], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1796⟩⟩, [10, 15, 16, 21], [12, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 6708⟩⟩, [10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23], [13, 14, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩], ⟨0, 10332⟩⟩, [11, 17, 18, 22], [12, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 19068⟩⟩, [13, 30, 32, 33], [14, 31, 34, 35]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨46, 0⟩, ⟨0, 72⟩], ⟨0, 17760⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 141⟩, ⟨0, 98⟩, ⟨0, 0⟩], ⟨0, 227712⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 80⟩, ⟨17, 0⟩], ⟨0, 80484⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 84828⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 48⟩, ⟨0, 5⟩, ⟨0, 51⟩], ⟨0, 95160⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨159, 0⟩, ⟨245, 0⟩, ⟨0, 0⟩], ⟨336612, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 44⟩, ⟨0, 42⟩, ⟨0, 25⟩], ⟨0, 92700⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 2⟩, ⟨46, 0⟩, ⟨0, 5⟩], ⟨21852, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 67⟩, ⟨0, 40⟩, ⟨0, 40⟩], ⟨0, 128124⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12540, 0⟩⟩, [30, 31, 34], [32, 33, 35]⟩,
      ⟨⟨![⟨0, 136⟩, ⟨0, 126⟩, ⟨0, 85⟩, ⟨0, 85⟩], ⟨0, 261456⟩⟩, [30, 31, 32], [33, 34, 35]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 5, 5, 4, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [5, 5, 4, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [11, 12, 12, 12, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [12, 12, 12, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [5, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [16, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10], [18, 5, 5, 14, 14, 19, 19, 19, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [5, 5, 14, 14, 19, 19, 19, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [21, 16, 16, 22, 22, 22, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [16, 16, 22, 22, 22, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [24, 24, 24, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [5, 14, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [16, 20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [20, 20, 20, 20, 20, 20, 15, 15, 15, 15, 15, 15], [1, 25, 25, 11, 11, 13, 13, 13, 13, 13, 13], [25, 25, 11, 11, 13, 13, 13, 13, 13, 13], [11, 26, 26, 13, 13, 13, 13, 13, 13], [26, 26, 13, 13, 13, 13, 13, 13], [27, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [17, 28, 28, 29, 29], [28, 28, 29, 29], [29, 17, 17], [17, 17], [28], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨18, by decide⟩],
    14134775254479530674266542114492878882097160490039086316337240741901238272⟩]

theorem w150D5Packet0112_fast : w150D5Packet0112.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0112_checked : w150D5Packet0112.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0112_fast

theorem w150D5Packet0112_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0112) 96745881600000000 140138496 = true := by decide +kernel

def w150D5Packet0113 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5937, 6867, 7968, 8844, 13584], 12⟩, [⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 9, 6, 4], ![0, 10, 9, 11, 6], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10602, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40452⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 31716⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42936⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45420⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 42276⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨40452, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0076 w150MassD5Chunk0076_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0077 w150MassD5Chunk0077_checked ⟨1, by decide⟩],
    14134775254479530674266542114492857104028273698406692074176630356900315136⟩]

theorem w150D5Packet0113_fast : w150D5Packet0113.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0113_checked : w150D5Packet0113.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0113_fast

theorem w150D5Packet0113_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0113) 96745881600000000 314896896 = true := by decide +kernel


end Goldbach.DS7.Finite
