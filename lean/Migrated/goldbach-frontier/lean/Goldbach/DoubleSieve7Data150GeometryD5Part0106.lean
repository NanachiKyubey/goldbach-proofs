import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part012
import Goldbach.DoubleSieve7Data150MassD5Part013
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0106 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6168, 6888, 7992, 9096, 13056], 12⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 6, 3], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 16788⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6504⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 6000⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 26724⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨34, 0⟩], ⟨9564, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49164⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨5, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨29292, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 4932⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨22, by decide⟩],
    14134775254479530674266542114492922438242722518591677042677718008700338176⟩,
  ⟨⟨⟨![4128, 5112, 5328, 5952, 8280], 8⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15072⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨26, by decide⟩],
    14134775254479530674266542114492922438240126360258889296151680886176219136⟩]

theorem w150D5Packet0106_fast : w150D5Packet0106.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0106_checked : w150D5Packet0106.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0106_fast

theorem w150D5Packet0106_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0106) 96745881600000000 2148415488 = true := by decide +kernel

def w150D5Packet0107 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5916, 7584, 7992, 9096, 12612], 12⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 6, 3], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 19632⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨8568, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨31512, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [1, 1], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨9, by decide⟩],
    14134775254479530674266542114492922438240126370162409610434723085335658496⟩]

theorem w150D5Packet0107_fast : w150D5Packet0107.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0107_checked : w150D5Packet0107.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0107_fast

theorem w150D5Packet0107_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0107) 96745881600000000 432718848 = true := by decide +kernel

def w150D5Packet0108 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10914, 12406, 13320, 14096, 21264], 20⟩, [⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 10, 4], ![0, 7, 11, 5, 4], ![0, 7, 11, 10, 4], ![0, 7, 12, 9, 10], ![0, 7, 12, 11, 10], ![0, 13, 7, 8, 9], ![0, 13, 7, 12, 9], ![0, 13, 14, 8, 9], ![0, 13, 14, 15, 9], ![0, 13, 16, 12, 9], ![0, 13, 16, 15, 9], ![0, 14, 6, 3, 4], ![0, 14, 8, 3, 4], ![0, 14, 8, 9, 10], ![0, 14, 8, 10, 4], ![0, 14, 17, 6, 4], ![0, 14, 17, 10, 4], ![0, 14, 17, 18, 10], ![0, 14, 15, 9, 10], ![0, 14, 15, 18, 10], ![0, 19, 12, 9, 10], ![0, 19, 12, 11, 10], ![0, 19, 16, 12, 9], ![0, 19, 16, 15, 9], ![0, 19, 15, 9, 10], ![0, 19, 15, 18, 10]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15072⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨0, 71⟩, ⟨0, 55⟩], ⟨0, 140340⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 51⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 70980⟩⟩, [0, 1, 2], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2], [18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 143172⟩⟩, [0, 1, 2], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 18516⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 191⟩, ⟨0, 213⟩, ⟨0, 165⟩], ⟨0, 406500⟩⟩, [3, 4], [8, 9]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 243⟩, ⟨0, 243⟩, ⟨0, 209⟩], ⟨0, 495084⟩⟩, [3, 4], [10, 11]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨12600, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 23], [15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 464⟩, ⟨0, 277⟩, ⟨0, 396⟩], ⟨0, 809856⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 412⟩, ⟨0, 247⟩, ⟨0, 352⟩], ⟨0, 721272⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨4, 0⟩, ⟨0, 183⟩, ⟨0, 0⟩], ⟨0, 128760⟩⟩, [5, 6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [5, 6, 7, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26], [10, 11, 13, 16, 17, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨420, 0⟩, ⟨233, 0⟩, ⟨352, 0⟩], ⟨696072, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨153, 0⟩, ⟨0, 165⟩], ⟨0, 148980⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨0, 12⟩, ⟨0, 165⟩], ⟨0, 257880⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨23520, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 86⟩, ⟨16, 0⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 86940⟩⟩, [12, 13, 14, 15, 16, 17], [27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [16, 27, 28, 29], [17, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 366⟩, ⟨0, 1026⟩, ⟨0, 2621⟩, ⟨0, 660⟩], ⟨0, 3069120⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨205, 0⟩, ⟨0, 123⟩], ⟨91752, 0⟩⟩, [18], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 122⟩, ⟨0, 326⟩, ⟨0, 819⟩, ⟨0, 326⟩], ⟨0, 1048056⟩⟩, [18], [25, 26]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 318⟩, ⟨0, 811⟩, ⟨0, 216⟩], ⟨0, 958416⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 94⟩, ⟨0, 239⟩, ⟨0, 64⟩], ⟨0, 283104⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨246, 0⟩, ⟨906, 0⟩, ⟨2501, 0⟩, ⟨0, 0⟩], ⟨2393760, 0⟩⟩, [19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨294, 0⟩, ⟨787, 0⟩, ⟨192, 0⟩], ⟨896352, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [22], [24]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 286⟩, ⟨0, 779⟩, ⟨0, 82⟩], ⟨0, 806712⟩⟩, [22, 23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 144⟩], ⟨0, 73824⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 30⟩, ⟨45, 0⟩], ⟨13260, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34380⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨46, 0⟩, ⟨3, 0⟩], ⟨36348, 0⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨46, 0⟩, ⟨0, 69⟩], ⟨0, 12324⟩⟩, [31], [32]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [16, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [17, 18, 18, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [18, 18, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 10, 10, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [10, 10, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [11, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20], [22, 22, 22, 23, 23, 23, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [28, 27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [27, 27, 27, 11, 11, 15, 15, 15, 15, 15, 15], [29, 30, 31, 31, 15, 15, 15, 15, 15, 15], [11, 31, 31, 15, 15, 15, 15, 15, 15], [31, 31, 15, 15, 15, 15, 15, 15], [32, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [33, 34, 34, 21, 21], [34, 34, 21, 21], [21, 35, 35], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0072 w150MassD5Chunk0072_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0073 w150MassD5Chunk0073_checked ⟨12, by decide⟩],
    14134775254479530674266542114492922438240126360258889314580410561376288768⟩]

theorem w150D5Packet0108_fast : w150D5Packet0108.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0108_checked : w150D5Packet0108.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0108_fast

theorem w150D5Packet0108_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0108) 96745881600000000 2415826944 = true := by decide +kernel


end Goldbach.DS7.Finite
