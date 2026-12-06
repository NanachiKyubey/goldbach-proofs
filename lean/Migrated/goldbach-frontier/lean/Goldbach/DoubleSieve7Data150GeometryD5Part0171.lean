import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part020
import Goldbach.DoubleSieve7Data150MassD5Part021
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0171 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5331, 6477, 7713, 8416, 11663], 11⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 2, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 6, 3, 4], ![0, 8, 1, 2, 4], ![0, 8, 7, 1, 4], ![0, 8, 7, 6, 4], ![0, 8, 9, 2, 6], ![0, 8, 9, 10, 2], ![0, 8, 2, 6, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨90888, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 106⟩], ⟨0, 202428⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 206856⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 99000⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 92712⟩⟩, [1, 2, 3], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 18828⟩⟩, [4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨4428, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 72738⟩⟩, [6], [9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 106⟩], ⟨0, 115968⟩⟩, [6], [11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 14364⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 12540⟩⟩, [7, 8], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨35796, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2], [3, 4, 5, 5, 6, 6, 6, 6, 6, 6], [7, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 6, 6, 6, 6, 6, 6], [3, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 11], [3, 12, 12, 13], [12, 12, 13], [14, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨2, by decide⟩],
    14134775254479525966440240574482349561400655112841864947482404985474383872⟩,
  ⟨⟨⟨![2855, 3263, 4427, 4580, 6475], 6⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨4, by decide⟩],
    14134775254479525966440240574482349561400655112842016063209854615097966592⟩,
  ⟨⟨⟨![2654, 2858, 3539, 3641, 5308], 5⟩, [⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨5, by decide⟩],
    14134775254479525966440240574482349561400655102938344651628092461515014144⟩]

theorem w150D5Packet0171_fast : w150D5Packet0171.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0171_checked : w150D5Packet0171.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0171_fast

theorem w150D5Packet0171_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0171) 96745881600000000 8517551232 = true := by decide +kernel

def w150D5Packet0172 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6655, 7291, 8963, 9792, 14099], 13⟩, [⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 8, 5, 3, 4], ![0, 8, 5, 6, 4], ![0, 8, 7, 3, 4], ![0, 8, 6, 7, 4], ![0, 8, 9, 7, 3], ![0, 8, 9, 10, 7], ![0, 11, 7, 2, 3], ![0, 11, 9, 7, 3], ![0, 11, 9, 10, 7], ![0, 11, 12, 2, 3], ![0, 11, 12, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 4, 5], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨102, 0⟩], ⟨107856, 0⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 27684⟩⟩, [3, 6], [8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [4, 5], [7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 94⟩, ⟨0, 94⟩], ⟨0, 129252⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨102, 0⟩], ⟨107856, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 64626⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 24540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [10], [13, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨80172, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 149124⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [4, 1, 7, 3, 3, 8, 8, 8, 8, 8], [1, 7, 3, 3, 8, 8, 8, 8, 8], [9, 6, 6, 8, 8, 8, 8, 8], [10, 10, 8, 8, 8, 8, 8], [11, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8], [12, 12, 13, 13], [14, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨20, by decide⟩],
    14134775254479525966440240574482349561400655112841864965911134660674453504⟩,
  ⟨⟨⟨![3464, 3770, 5009, 5264, 7693], 7⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1242, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0119 w150MassD5Chunk0119_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨0, by decide⟩],
    14134775254479525966440240574482349561400655112842016081638584290298036224⟩,
  ⟨⟨⟨![5086, 6302, 6910, 7366, 10336], 10⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 5, 6], ![0, 8, 3, 4, 5], ![0, 8, 3, 5, 6], ![0, 8, 7, 5, 6], ![0, 8, 7, 9, 3], ![0, 8, 7, 3, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨58740, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71724, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨61380, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 59⟩, ⟨43, 0⟩, ⟨0, 59⟩], ⟨0, 50700⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 59⟩], ⟨0, 11760⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 8928⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [3, 1, 5, 5], [1, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨9, by decide⟩],
    14134775254479525966440240574482349561398058954509077219385097538150334464⟩]

theorem w150D5Packet0172_fast : w150D5Packet0172.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0172_checked : w150D5Packet0172.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0172_fast

theorem w150D5Packet0172_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0172) 96745881600000000 10122734784 = true := by decide +kernel

def w150D5Packet0173 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4418, 5650, 6108, 6784, 9440], 9⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨37620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨40260, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 92712⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 89568⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨15, by decide⟩],
    14134775254479525966440240574482349561398058964412597533668139737309773824⟩,
  ⟨⟨⟨![8085, 9167, 10231, 10601, 15916], 15⟩, [⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 558, 684, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 1, 2, 7, 8], ![0, 1, 2, 8, 4], ![0, 1, 5, 2, 7], ![0, 9, 2, 3, 4], ![0, 9, 10, 2, 3], ![0, 9, 11, 2, 4], ![0, 9, 11, 12, 2], ![0, 13, 5, 2, 3], ![0, 13, 5, 6, 3], ![0, 13, 10, 2, 3], ![0, 14, 5, 2, 7], ![0, 14, 2, 7, 8], ![0, 14, 2, 8, 4], ![0, 14, 11, 8, 4], ![0, 14, 11, 2, 4], ![0, 14, 11, 12, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 149⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 218952⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨145, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨287904, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [0], [5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨153, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨150000, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 10, 11, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨44820, 0⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨169, 0⟩, ⟨169, 0⟩, ⟨110, 0⟩], ⟨329280, 0⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 298⟩, ⟨0, 2695⟩, ⟨0, 196⟩], ⟨0, 2196180⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨157, 0⟩, ⟨157, 0⟩, ⟨106, 0⟩], ⟨308592, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨44820, 0⟩⟩, [1, 2, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44820⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨89640, 0⟩⟩, [6], [8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 145⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 174132⟩⟩, [6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 161⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 125868⟩⟩, [6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨48264, 0⟩⟩, [6, 7, 8, 9], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨89640, 0⟩⟩, [7, 10, 11, 12], [8, 9, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34476⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨161, 0⟩, ⟨161, 0⟩, ⟨161, 0⟩], ⟨353412, 0⟩⟩, [10, 11, 12], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨165, 0⟩, ⟨114, 0⟩, ⟨106, 0⟩], ⟨284460, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨169, 0⟩, ⟨118, 0⟩, ⟨110, 0⟩], ⟨294804, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨10344, 0⟩⟩, [14, 15], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨59, 0⟩, ⟨0, 43⟩], ⟨20688, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨24, 0⟩, ⟨67, 0⟩, ⟨0, 35⟩], ⟨41376, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [7, 8, 8, 9, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 8, 9, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [10, 11, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [11, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6], [4, 12, 12, 13, 13, 13, 14, 15, 15, 15, 15, 15], [16, 16, 13, 13, 13, 14, 15, 15, 15, 15, 15], [9, 13, 13, 13, 14, 15, 15, 15, 15, 15], [13, 13, 13, 14, 15, 15, 15, 15, 15], [17, 18, 16, 19, 19, 19, 19, 19], [18, 16, 19, 19, 19, 19, 19], [16, 19, 19, 19, 19, 19], [20, 20, 20, 20, 20], [21, 22, 23, 23], [22, 23, 23], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0120 w150MassD5Chunk0120_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0121 w150MassD5Chunk0121_checked ⟨13, by decide⟩],
    14134775254479525966440240574482349561398058954509077237813827213350404096⟩]

theorem w150D5Packet0173_fast : w150D5Packet0173.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0173_checked : w150D5Packet0173.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0173_fast

theorem w150D5Packet0173_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0173) 96745881600000000 3436371744 = true := by decide +kernel


end Goldbach.DS7.Finite
