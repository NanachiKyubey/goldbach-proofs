import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part016
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0136 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4116, 4892, 5384, 5400, 9008], 8⟩, [⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨86880, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨49, 0⟩, ⟨48, 0⟩], ⟨119328, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨86400, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨12, by decide⟩],
    14134775254479527535715721189204891553095831404120525186216147499725357056⟩,
  ⟨⟨⟨![4104, 4888, 5392, 5400, 9016], 8⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨25, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨44340, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨60564, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 48⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 121128⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨16, by decide⟩],
    14134775254479527535715721189204891553095831404120676301943597129348939776⟩,
  ⟨⟨⟨![5988, 7020, 8080, 8096, 14016], 12⟩, [⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨33360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 13392⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9024, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 912⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨24336, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 2400⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 6288⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩, ⟨36, 0⟩], ⟨1488, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107808⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨28, by decide⟩],
    14134775254479527535715721189204869775026944612488282059782986744348016640⟩]

theorem w150D5Packet0136_fast : w150D5Packet0136.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0136_checked : w150D5Packet0136.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0136_fast

theorem w150D5Packet0136_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0136) 96745881600000000 26557440 = true := by decide +kernel

def w150D5Packet0137 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6120, 7320, 8080, 8096, 13584], 12⟩, [⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 6], ![0, 10, 5, 6, 4], ![0, 10, 5, 3, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 6], ![0, 10, 8, 5, 6], ![0, 10, 8, 9, 6]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨53448, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 19176⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨15564, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨2472, 0⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 52⟩, ⟨51, 0⟩, ⟨0, 153⟩], ⟨0, 126072⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨63036, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨25, 0⟩, ⟨0, 24⟩], ⟨1236, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨2, by decide⟩],
    14134775254479527535715721189204869775024348464059014645968721496183406592⟩,
  ⟨⟨⟨![4314, 4734, 6060, 6072, 11220], 9⟩, [⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![456, 456, 676, 676, 1336], 1⟩, ⟨![456, 456, 672, 676, 1340], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨35, 0⟩], ⟨0, 912⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 35⟩], ⟨0, 21936⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨35, 0⟩], ⟨21936, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 35⟩, ⟨35, 0⟩], ⟨0, 912⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨8, by decide⟩],
    14134775254479527535715721189204858885991203142457451231795548927765250048⟩,
  ⟨⟨⟨![5046, 5202, 5392, 6132, 7028], 8⟩, [⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 2⟩], ⟨0, 30420⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26208⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨12, by decide⟩],
    14134775254479527535715674421153150306346937078152131759259975587071000576⟩]

theorem w150D5Packet0137_fast : w150D5Packet0137.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0137_checked : w150D5Packet0137.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0137_fast

theorem w150D5Packet0137_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0137) 96745881600000000 117379584 = true := by decide +kernel


end Goldbach.DS7.Finite
