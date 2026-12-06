import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part017
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0144 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9472, 10716, 12132, 13188, 19292], 18⟩, [⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 5], ![0, 1, 8, 9, 3], ![0, 1, 8, 2, 3], ![0, 1, 10, 2, 5], ![0, 1, 10, 7, 5], ![0, 1, 10, 8, 2], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 12, 3, 4], ![0, 11, 6, 5, 4], ![0, 11, 6, 7, 5], ![0, 11, 12, 6, 4], ![0, 11, 12, 13, 6], ![0, 11, 13, 6, 7], ![0, 11, 13, 14, 7], ![0, 15, 10, 2, 5], ![0, 15, 10, 7, 5], ![0, 15, 10, 8, 2], ![0, 15, 11, 2, 5], ![0, 15, 16, 8, 2], ![0, 15, 16, 11, 2], ![0, 15, 11, 7, 5], ![0, 15, 11, 14, 7], ![0, 16, 8, 9, 3], ![0, 16, 8, 2, 3], ![0, 16, 17, 9, 3], ![0, 16, 17, 12, 3], ![0, 16, 11, 2, 3], ![0, 16, 11, 12, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨81, 0⟩, ⟨32, 0⟩], ⟨79584, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩], ⟨36576, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 32⟩], ⟨0, 13728⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨32928, 0⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 29280⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20], [12, 13, 14, 15, 16, 17, 24, 25]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 31968⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [2, 12, 14, 15], [3, 13, 16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 36⟩], ⟨0, 39720⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [2, 3], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨816, 0⟩, ⟨32, 0⟩], ⟨573504, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨35844, 0⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨98, 0⟩], ⟨77028, 0⟩⟩, [6, 18], [7, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 77028⟩⟩, [6, 18], [8, 20]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 106⟩], ⟨0, 83316⟩⟩, [7, 19], [8, 20]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨68, 0⟩, ⟨17, 0⟩], ⟨85284, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 52128⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33156, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [9, 10, 11], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨13860, 0⟩⟩, [12, 13, 24], [16, 17, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 35388⟩⟩, [12, 13, 14, 15, 16, 17], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16416, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨94, 0⟩, ⟨4, 0⟩], ⟨13860, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [18, 19, 20, 22], [21, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 60060⟩⟩, [18, 19, 20], [22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 35388⟩⟩, [18, 19, 20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 123228⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨66312, 0⟩⟩, [21], [24, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨70776, 0⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨47, 0⟩, ⟨752, 0⟩, ⟨32, 0⟩], ⟨566208, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 52128⟩⟩, [26, 27, 30], [28, 29, 31]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 739⟩, ⟨0, 799⟩, ⟨0, 34⟩], ⟨0, 1421856⟩⟩, [26, 27], [30, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨64, 0⟩, ⟨799, 0⟩, ⟨34, 0⟩], ⟨618336, 0⟩⟩, [28, 29], [30, 31]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [11, 12, 12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [12, 12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [13, 14, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [15, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7], [16, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [8, 21, 21, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [25, 8, 8, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [8, 8, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [26, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24], [13, 14, 27, 28, 28, 5, 5, 29, 29, 29, 29, 29, 29], [15, 27, 28, 28, 5, 5, 29, 29, 29, 29, 29, 29], [27, 28, 28, 5, 5, 29, 29, 29, 29, 29, 29], [30, 30, 31, 31, 29, 29, 29, 29, 29, 29], [27, 32, 32, 29, 29, 29, 29, 29, 29], [32, 32, 29, 29, 29, 29, 29, 29], [22, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29], [33, 34, 34, 35, 35], [34, 34, 35, 35], [36, 37, 37], [37, 37], [34], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨6, by decide⟩],
    14134775254479527535715674421152540520345414766329201577685730528518471680⟩]

theorem w150D5Packet0144_fast : w150D5Packet0144.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0144_checked : w150D5Packet0144.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0144_fast

theorem w150D5Packet0144_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0144) 96745881600000000 124809216 = true := by decide +kernel

def w150D5Packet0145 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7918, 9162, 10784, 11800, 17936], 16⟩, [⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 11, 4], ![0, 9, 11, 3, 4], ![0, 9, 11, 12, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 14, 6, 3], ![0, 13, 14, 12, 3], ![0, 13, 11, 3, 4], ![0, 13, 11, 12, 3], ![0, 15, 8, 5, 4], ![0, 15, 8, 7, 4], ![0, 15, 13, 7, 4], ![0, 15, 13, 11, 4], ![0, 15, 10, 5, 4], ![0, 15, 10, 11, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨35844, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨30876, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩], ⟨34200, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10602, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨123540, 0⟩⟩, [8, 18, 19, 22], [9, 20, 21, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 28188⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩, ⟨15, 0⟩], ⟨9072, 0⟩⟩, [10, 12, 13, 16], [11, 14, 15, 17]⟩,
      ⟨⟨![⟨0, 309⟩, ⟨0, 289⟩, ⟨510, 0⟩, ⟨0, 255⟩], ⟨0, 163344⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨859, 0⟩, ⟨799, 0⟩, ⟨0, 0⟩, ⟨765, 0⟩], ⟨1448424, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨28188, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43140, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 34⟩, ⟨765, 0⟩, ⟨0, 0⟩], ⟨492876, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨133476, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨128508, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 65166⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 5, 5, 4, 4, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [5, 5, 4, 4, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [12, 11, 11, 13, 13, 14, 14, 14, 14, 14, 14], [11, 11, 13, 13, 14, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14, 14], [11, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [1, 9, 9, 17, 17], [9, 9, 17, 17], [18, 19, 19], [19, 19], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0098 w150MassD5Chunk0098_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨2, by decide⟩],
    14134775254479527535715674421152496964205045034635145678973783758048591872⟩]

theorem w150D5Packet0145_fast : w150D5Packet0145.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0145_checked : w150D5Packet0145.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0145_fast

theorem w150D5Packet0145_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0145) 96745881600000000 173627904 = true := by decide +kernel

def w150D5Packet0146 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5929, 6843, 8096, 8812, 13520], 12⟩, [⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩], ⟨93168, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨27342, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨88200, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨127644, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨90684, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨125160, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩], ⟨122676, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 53⟩], ⟨0, 127644⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [7, 8, 8], [8, 8], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨14, by decide⟩],
    14134775254479527535715674421152496964205045034635296794701233387672174592⟩,
  ⟨⟨⟨![6198, 7346, 8088, 8144, 13424], 12⟩, [⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 7], ![0, 1, 3, 7, 4], ![0, 1, 5, 3, 6], ![0, 1, 5, 8, 6], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 11, 10, 3, 4], ![0, 11, 3, 6, 7], ![0, 11, 3, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0, 2, 3, 7], [1, 4, 5, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨87240, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 16224⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨98, 0⟩, ⟨49, 0⟩], ⟨99372, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 43392⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 0, 0, 3, 3, 3, 4, 4, 4], [0, 0, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [0, 8, 8, 8], [8, 8, 8], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨26, by decide⟩],
    14134775254479527535715674421152496964202448876302357950876476310724542464⟩]

theorem w150D5Packet0146_fast : w150D5Packet0146.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0146_checked : w150D5Packet0146.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0146_fast

theorem w150D5Packet0146_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0146) 96745881600000000 43319808 = true := by decide +kernel


end Goldbach.DS7.Finite
