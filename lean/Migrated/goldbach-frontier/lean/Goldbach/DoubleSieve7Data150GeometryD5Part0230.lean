import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0230 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7328, 7992, 8132, 8172, 11576], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 6, 4], ![0, 10, 11, 8, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 44412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨3396, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨107892, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨3396, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 34⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 59556⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨18, by decide⟩],
    14134775043854942629325867178646381306343126076965533060615107237390581760⟩,
  ⟨⟨⟨![7264, 9988, 10280, 10756, 15712], 15⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 3, 6, 4], ![0, 7, 10, 8, 3], ![0, 7, 10, 8, 11], ![0, 7, 8, 9, 12], ![0, 7, 8, 12, 11], ![0, 13, 9, 5, 4], ![0, 13, 1, 5, 4], ![0, 13, 1, 6, 4], ![0, 13, 7, 9, 4], ![0, 13, 7, 6, 4], ![0, 13, 7, 9, 12], ![0, 13, 7, 12, 11], ![0, 13, 7, 10, 11], ![0, 13, 14, 10, 11]], [
      ⟨⟨![⟨51, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨31776, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨39948, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71724, 0⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨18624, 0⟩⟩, [0, 1, 2], [16, 17, 18]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨0, 117⟩, ⟨165, 0⟩], ⟨165684, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 3396⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [3, 4, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [3, 4, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨0, 43⟩, ⟨59, 0⟩], ⟨50700, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [16, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨1572, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨90516, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 177⟩, ⟨0, 118⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 176232⟩⟩, [10, 13], [11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨885, 0⟩, ⟨86, 0⟩, ⟨0, 118⟩], ⟨560580, 0⟩⟩, [10], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 31776⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨3009, 0⟩, ⟨2891, 0⟩, ⟨494, 0⟩, ⟨0, 118⟩], ⟨3556524, 0⟩⟩, [11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨118, 0⟩, ⟨1003, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨865728, 0⟩⟩, [13], [15]⟩,
      ⟨⟨![⟨3127, 0⟩, ⟨3009, 0⟩, ⟨612, 0⟩, ⟨0, 0⟩], ⟨3861672, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨1003, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨810096, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1007, 0⟩, ⟨208, 0⟩, ⟨4, 0⟩], ⟨820440, 0⟩⟩, [16, 17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [5, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10], [11, 11, 12, 12, 9, 9, 9, 9, 9, 9, 10, 10, 10], [8, 13, 13, 9, 9, 9, 9, 9, 9, 10, 10, 10], [13, 13, 9, 9, 9, 9, 9, 9, 10, 10, 10], [7, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [14, 14, 15, 15, 15, 16, 16, 16], [17, 18, 18, 18, 16, 16, 16], [18, 18, 18, 16, 16, 16], [14, 19, 16, 16, 16], [20, 16, 16, 16], [16, 16, 16], [21, 22], [22], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨5, by decide⟩],
    14134775043854942629325867178646294194057194316718886418286875029528379392⟩]

theorem w150D5Packet0230_fast : w150D5Packet0230.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0230_checked : w150D5Packet0230.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0230_fast

theorem w150D5Packet0230_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0230) 96745881600000000 805079040 = true := by decide +kernel

def w150D5Packet0231 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5296, 5424, 5896, 8520], 8⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨92712, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨59052, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨24576, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨9, by decide⟩],
    14134775043854942629325867178646294194057194326622406732569917228687818752⟩,
  ⟨⟨⟨![7052, 9320, 9484, 9540, 15004], 14⟩, [⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 7, 1], ![0, 5, 7, 1, 4], ![0, 5, 7, 9, 4], ![0, 5, 7, 10, 8], ![0, 5, 7, 9, 10], ![0, 11, 5, 10, 8], ![0, 11, 5, 6, 8], ![0, 11, 12, 5, 6], ![0, 13, 1, 2, 3], ![0, 13, 5, 1, 3], ![0, 13, 5, 6, 1], ![0, 13, 12, 5, 6]], [
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨125940, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [0], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [0], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨71, 0⟩, ⟨47, 0⟩], ⟨125940, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨189, 0⟩, ⟨165, 0⟩], ⟨372540, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨424, 0⟩, ⟨3229, 0⟩, ⟨3229, 0⟩, ⟨2821, 0⟩], ⟨6464316, 0⟩⟩, [1], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 123300⟩⟩, [1, 2, 3, 4, 5, 6, 7], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [2, 8, 9, 10], [3, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [2, 3, 6], [4, 5, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨0, 117⟩, ⟨165, 0⟩], ⟨165684, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩], ⟨0, 5172⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨660, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [11], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 9, 9, 10, 10, 6, 6, 6, 7, 7, 7, 7], [9, 9, 10, 10, 6, 6, 6, 7, 7, 7, 7], [11, 12, 12, 6, 6, 6, 7, 7, 7, 7], [12, 12, 6, 6, 6, 7, 7, 7, 7], [9, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [13, 14, 8, 8, 8, 8], [14, 8, 8, 8, 8], [8, 8, 8, 8], [15, 15, 16], [17, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨24, by decide⟩],
    14134775043854942629325867178646294194057194316718886436715604704728449024⟩,
  ⟨⟨⟨![2296, 3308, 3388, 3436, 5572], 5⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨25, by decide⟩],
    14134775043854942629325867178646294194057194326622406750998646903887888384⟩]

theorem w150D5Packet0231_fast : w150D5Packet0231.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0231_checked : w150D5Packet0231.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0231_fast

theorem w150D5Packet0231_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0231) 96745881600000000 24557568 = true := by decide +kernel


end Goldbach.DS7.Finite
