import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part021
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0174 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6304, 7128, 8136, 8742, 12890], 12⟩, [⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 1, 5, 7, 3], ![0, 1, 2, 6, 8], ![0, 1, 2, 8, 4], ![0, 9, 2, 6, 8], ![0, 9, 2, 8, 4], ![0, 9, 10, 6, 8], ![0, 9, 2, 3, 4], ![0, 11, 5, 2, 3], ![0, 11, 5, 7, 3], ![0, 11, 9, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 98⟩], ⟨0, 42552⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨111504, 0⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 89160⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11], [9, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 94536⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 102⟩, ⟨0, 2499⟩, ⟨0, 196⟩], ⟨0, 1843380⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨106, 0⟩], ⟨117792, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 48336⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨13860, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 100788⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 105252⟩⟩, [6, 7, 8], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 157704⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 5, 5, 5], [6, 6, 7, 7, 3, 3, 3, 4, 5, 5, 5], [8, 9, 9, 3, 3, 3, 4, 5, 5, 5], [9, 9, 3, 3, 3, 4, 5, 5, 5], [6, 3, 3, 3, 4, 5, 5, 5], [3, 3, 3, 4, 5, 5, 5], [10, 11, 12, 13, 13, 13], [11, 12, 13, 13, 13], [12, 13, 13, 13], [14, 14, 14], [15, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨5, by decide⟩],
    14134775254479525966440240574482349561398058964412597552096869412509843456⟩,
  ⟨⟨⟨![5935, 6861, 8144, 8836, 13424], 12⟩, [⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 7, 6], ![0, 1, 8, 3, 4], ![0, 1, 8, 4, 6], ![0, 9, 8, 3, 4], ![0, 9, 8, 4, 6], ![0, 9, 10, 8, 6], ![0, 11, 10, 8, 6], ![0, 11, 1, 8, 6], ![0, 11, 1, 7, 6]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [0, 1, 4, 6], [2, 3, 5, 7]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨92712, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 39444⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨55, 0⟩], ⟨167952, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 94032⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 128508⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨17, by decide⟩],
    14134775254479525966440240574482306005257689232718541653384922642039963648⟩]

theorem w150D5Packet0174_fast : w150D5Packet0174.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0174_checked : w150D5Packet0174.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0174_fast

theorem w150D5Packet0174_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0174) 96745881600000000 239413248 = true := by decide +kernel

def w150D5Packet0175 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8311, 9429, 11840, 12520, 19100], 17⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 780, 780, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 7, 4], ![0, 1, 6, 3, 4], ![0, 1, 8, 5, 3], ![0, 1, 8, 6, 3], ![0, 9, 10, 1, 2], ![0, 9, 10, 11, 2], ![0, 9, 1, 2, 4], ![0, 9, 1, 7, 4], ![0, 9, 11, 2, 4], ![0, 9, 11, 12, 4], ![0, 13, 9, 7, 4], ![0, 13, 9, 12, 4], ![0, 13, 6, 7, 4], ![0, 13, 6, 3, 4], ![0, 13, 14, 12, 4], ![0, 13, 14, 3, 4], ![0, 15, 9, 10, 11], ![0, 15, 9, 11, 12], ![0, 15, 13, 9, 12], ![0, 15, 13, 14, 12], ![0, 15, 16, 13, 14]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩], ⟨136620, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨59, 0⟩], ⟨138444, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩], ⟨2484, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 0⟩⟩, [6, 7, 18], [10, 11, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 130332⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 43140⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 102⟩, ⟨204, 0⟩], ⟨123036, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 126684⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 109⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 258840⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2695⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2805⟩], ⟨0, 6676944⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2805, 0⟩, ⟨2805, 0⟩, ⟨2499, 0⟩, ⟨2915, 0⟩], ⟨6813564, 0⟩⟩, [12, 13, 16], [14, 15, 17]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 3193134⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2695⟩], ⟨0, 6540324⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 912⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨0, 16416⟩⟩, [18, 19], [22]⟩,
      ⟨⟨![⟨2707, 0⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨2499, 0⟩], ⟨0, 44688⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 50160⟩⟩, [20, 21], [22]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [15, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12], [16, 17, 17, 18, 18, 19, 19, 19, 19, 19], [17, 17, 18, 18, 19, 19, 19, 19, 19], [20, 21, 21, 19, 19, 19, 19, 19], [21, 21, 19, 19, 19, 19, 19], [17, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19], [10, 22, 22, 23], [22, 22, 23], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0122 w150MassD5Chunk0122_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0123 w150MassD5Chunk0123_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨2, by decide⟩],
    14134775254479525966440240574482306005257689232718692769112372271663546368⟩,
  ⟨⟨⟨![4104, 4888, 5424, 5440, 8944], 8⟩, [⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 1, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨87240, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨6, by decide⟩],
    14134775254479525966440240574482306005255093074385753925287615194715914240⟩]

theorem w150D5Packet0175_fast : w150D5Packet0175.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0175_checked : w150D5Packet0175.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0175_fast

theorem w150D5Packet0175_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0175) 96745881600000000 2018055168 = true := by decide +kernel

def w150D5Packet0176 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5094, 6098, 6776, 6840, 11192], 10⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 9, 8, 2, 3], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 119076⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [5], [6, 7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨14, by decide⟩],
    14134775254479525966440240574482306005255093084289274239570657393875353600⟩,
  ⟨⟨⟨![6102, 7314, 8132, 8156, 13496], 12⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 1, 4, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 1, 6], ![0, 7, 10, 8, 6], ![0, 11, 1, 3, 4], ![0, 11, 7, 1, 4], ![0, 11, 7, 10, 1]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 44340⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 202⟩, ⟨0, 206⟩, ⟨51, 0⟩, ⟨0, 102⟩], ⟨0, 262956⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 148716⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [3, 4, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨28560, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 252144⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 69⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 99144⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0124 w150MassD5Chunk0124_checked ⟨26, by decide⟩],
    14134775254479525966440240574482306005255093084289425355298107023498936320⟩]

theorem w150D5Packet0176_fast : w150D5Packet0176.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0176_checked : w150D5Packet0176.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0176_fast

theorem w150D5Packet0176_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0176) 96745881600000000 14532096 = true := by decide +kernel


end Goldbach.DS7.Finite
