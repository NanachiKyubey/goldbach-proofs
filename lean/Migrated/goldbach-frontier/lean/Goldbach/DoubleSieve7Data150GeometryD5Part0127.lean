import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0127 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7098, 7422, 9312, 11496, 15072], 14⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 5, 4], ![0, 1, 5, 7, 8], ![0, 1, 5, 6, 8], ![0, 1, 2, 9, 8], ![0, 1, 2, 6, 8], ![0, 10, 1, 3, 4], ![0, 11, 1, 7, 8], ![0, 11, 1, 9, 8], ![0, 11, 12, 7, 8], ![0, 13, 5, 7, 8], ![0, 13, 5, 6, 8], ![0, 13, 12, 7, 8]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨323, 0⟩, ⟨0, 13⟩], ⟨222684, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨38, 0⟩, ⟨17, 0⟩], ⟨58164, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨331, 0⟩, ⟨0, 26⟩], ⟨206328, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨10968, 0⟩⟩, [0, 1, 2, 7], [5, 6, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 17⟩], ⟨0, 58164⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨6000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 331⟩, ⟨26, 0⟩], ⟨0, 206328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 399⟩, ⟨367, 0⟩, ⟨0, 662⟩, ⟨52, 0⟩], ⟨0, 412656⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 399⟩, ⟨95, 0⟩, ⟨494, 0⟩, ⟨0, 220⟩], ⟨0, 4656⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨0, 247⟩, ⟨68, 0⟩], ⟨0, 70128⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨9504, 0⟩⟩, [7], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 9936⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 16788⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6504⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [7, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6], [8, 9, 9, 4, 5, 5, 5, 6, 6, 6], [9, 9, 4, 5, 5, 5, 6, 6, 6], [10, 4, 5, 5, 5, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6], [3, 3, 3, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨5, by decide⟩],
    14134775254479530674266518730466725143796031259634353582149403513779650560⟩,
  ⟨⟨⟨![6084, 7380, 7992, 9504, 12240], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 2], ![0, 10, 1, 2, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 35802⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 6396⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3246⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 24108⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2460⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14682, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27222, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12540, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 126⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨17, by decide⟩],
    14134775254479530674266518730466725143793435111205086149906408590414970880⟩]

theorem w150D5Packet0127_fast : w150D5Packet0127.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0127_checked : w150D5Packet0127.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0127_fast

theorem w150D5Packet0127_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0127) 96745881600000000 1086151680 = true := by decide +kernel

def w150D5Packet0128 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5562, 5670, 6660, 7896, 10212], 10⟩, [⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 9, 8, 2, 4], ![0, 9, 1, 2, 4], ![0, 9, 1, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1926, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3246⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2460⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨252, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨25, by decide⟩],
    14134775254479530674266518730466725143793435111205086168335138265615040512⟩,
  ⟨⟨⟨![6162, 6630, 8652, 10776, 14580], 13⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 9, 1], ![0, 7, 10, 1, 6], ![0, 7, 10, 9, 1], ![0, 7, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 11, 3, 4], ![0, 7, 11, 12, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 12, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨45396, 0⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨36228, 0⟩⟩, [3, 5], [4, 6]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨38052, 0⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨10968, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 18900⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 0⟩, ⟨323, 0⟩, ⟨0, 34⟩], ⟨151800, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨38, 0⟩, ⟨17, 0⟩], ⟨58164, 0⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨437, 0⟩, ⟨361, 0⟩, ⟨399, 0⟩, ⟨357, 0⟩], ⟨953316, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44052, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 14112⟩⟩, [9, 10], [11, 12]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 5, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6], [4, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [8, 9, 9, 10, 10], [9, 9, 10, 10], [11, 12, 12], [12, 12], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0086 w150MassD5Chunk0086_checked ⟨38, by decide⟩],
    14134775254479530674266518730466681587653065379511030269623191495145160704⟩]

theorem w150D5Packet0128_fast : w150D5Packet0128.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0128_checked : w150D5Packet0128.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0128_fast

theorem w150D5Packet0128_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0128) 96745881600000000 280931328 = true := by decide +kernel


end Goldbach.DS7.Finite
