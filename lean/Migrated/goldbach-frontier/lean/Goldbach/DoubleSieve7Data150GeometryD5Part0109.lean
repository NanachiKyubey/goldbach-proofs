import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part013
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0109 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9504, 10764, 11988, 13236, 19308], 18⟩, [⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 6, 3], ![0, 1, 7, 3, 4], ![0, 1, 7, 8, 4], ![0, 1, 9, 6, 3], ![0, 1, 9, 7, 3], ![0, 1, 10, 5, 4], ![0, 1, 10, 8, 4], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 2, 6, 3], ![0, 11, 12, 3, 4], ![0, 11, 13, 6, 3], ![0, 11, 13, 12, 3], ![0, 11, 12, 5, 4], ![0, 11, 12, 14, 5], ![0, 15, 7, 3, 4], ![0, 15, 7, 8, 4], ![0, 15, 12, 3, 4], ![0, 15, 10, 5, 4], ![0, 15, 10, 8, 4], ![0, 15, 12, 5, 4], ![0, 15, 12, 14, 5], ![0, 15, 16, 10, 5], ![0, 15, 16, 14, 5], ![0, 17, 9, 6, 3], ![0, 17, 9, 7, 3], ![0, 17, 13, 6, 3], ![0, 17, 13, 12, 3], ![0, 17, 15, 7, 3], ![0, 17, 15, 12, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨32, 0⟩], ⟨25152, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 32⟩], ⟨0, 25152⟩⟩, [0, 9], [2, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 10560⟩⟩, [0, 1, 2, 5, 26], [3, 4, 6, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 20, 21, 24, 26, 27, 30], [9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 25, 28, 29, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 27960⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27], [17, 18, 19, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [15, 16, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 33336⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 36⟩], ⟨0, 28296⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 47⟩, ⟨30, 0⟩], ⟨0, 7440⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 12360⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩], ⟨34800, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨38, 0⟩], ⟨41088, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [9, 10, 11, 13, 28], [12, 14, 29]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 20544⟩⟩, [9, 10, 11], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 10104⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 28, 29], [17, 18, 19, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 13704⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨21732, 0⟩⟩, [12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23964, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨4992, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨39588, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨31836, 0⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 50808⟩⟩, [17, 18, 19], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 25908⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨6108, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36300⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨0, 1644⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨12036, 0⟩⟩, [22, 23], [24, 25]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [2, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [0, 1, 15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [9, 15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 16, 16, 7, 7, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 20, 21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 22, 22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [22, 22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [23, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19], [24, 5, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [5, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [27, 5, 5, 28, 28, 29, 29, 29, 29, 29, 29], [5, 5, 28, 28, 29, 29, 29, 29, 29, 29], [30, 31, 31, 29, 29, 29, 29, 29, 29], [31, 31, 29, 29, 29, 29, 29, 29], [5, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29], [2, 5, 5, 6, 6], [5, 5, 6, 6], [15, 17, 17], [17, 17], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨18, by decide⟩],
    14134775254479530674266542114492922438240126370162409628863452760535728128⟩]

theorem w150D5Packet0109_fast : w150D5Packet0109.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0109_checked : w150D5Packet0109.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0109_fast

theorem w150D5Packet0109_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0109) 96745881600000000 687771648 = true := by decide +kernel

def w150D5Packet0110 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7932, 9204, 10656, 11856, 17952], 16⟩, [⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 5, 4], ![0, 9, 12, 11, 4], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 4], ![0, 13, 14, 7, 4], ![0, 13, 14, 11, 4], ![0, 15, 8, 5, 4], ![0, 15, 8, 7, 4], ![0, 15, 12, 5, 4], ![0, 15, 12, 11, 4], ![0, 15, 14, 7, 4], ![0, 15, 14, 11, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0, 2, 3, 6, 8, 9, 12, 13, 14, 15, 16, 17], [1, 4, 5, 7, 10, 11, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43140⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11718⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6504, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨14112, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 51912⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 40656⟩⟩, [8, 12, 13, 14], [9, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [10, 18, 19, 20], [11, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22026⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨31422, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨7824, 0⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [4, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 0, 0, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [0, 0, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [2, 10, 10, 8, 8, 0, 0, 0, 0, 0, 0], [10, 10, 8, 8, 0, 0, 0, 0, 0, 0], [8, 11, 11, 0, 0, 0, 0, 0, 0], [11, 11, 0, 0, 0, 0, 0, 0], [12, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 13, 13, 9, 9], [13, 13, 9, 9], [9, 14, 14], [14, 14], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0074 w150MassD5Chunk0074_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨14, by decide⟩],
    14134775254479530674266542114492878882099756638468353730151505990065848320⟩]

theorem w150D5Packet0110_fast : w150D5Packet0110.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0110_checked : w150D5Packet0110.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0110_fast

theorem w150D5Packet0110_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0110) 96745881600000000 592966656 = true := by decide +kernel

def w150D5Packet0111 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6270, 7370, 7992, 8144, 13424], 12⟩, [⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 3, 7, 4], ![0, 1, 3, 8, 7], ![0, 9, 3, 7, 4], ![0, 9, 3, 8, 7], ![0, 9, 10, 8, 7], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨34380, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨77400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 12⟩], ⟨0, 2172⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨43, 0⟩, ⟨0, 72⟩], ⟨0, 19776⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨75, 0⟩, ⟨115, 0⟩, ⟨0, 0⟩], ⟨159072, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 28896⟩⟩, [6, 7, 8], [9, 10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0075 w150MassD5Chunk0075_checked ⟨26, by decide⟩],
    14134775254479530674266542114492878882097160480135566002054198542741798912⟩]

theorem w150D5Packet0111_fast : w150D5Packet0111.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0111_checked : w150D5Packet0111.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0111_fast

theorem w150D5Packet0111_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0111) 96745881600000000 20275200 = true := by decide +kernel


end Goldbach.DS7.Finite
