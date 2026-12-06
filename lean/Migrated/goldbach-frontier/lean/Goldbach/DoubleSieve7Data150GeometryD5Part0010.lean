import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part001
import Goldbach.DoubleSieve7Data150MassD5Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0010 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2348, 2552, 2756, 3130, 7214], 5⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨6, by decide⟩],
    14134775254479536951368604877540364006258837753913719491284309212053635072⟩,
  ⟨⟨⟨![2382, 2722, 2926, 3028, 6942], 5⟩, [⟨![456, 592, 592, 592, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 558, 558, 558, 1470], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨7, by decide⟩],
    14134775254479536951368604877540364006258837100281378748603524065332822016⟩,
  ⟨⟨⟨![2399, 2467, 2569, 2773, 7792], 5⟩, [⟨![507, 507, 507, 507, 1572], 1⟩, ⟨![456, 456, 558, 558, 1572], 1⟩, ⟨![456, 524, 524, 524, 1572], 1⟩, ⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![524, 524, 524, 524, 1504], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨8, by decide⟩],
    14134775254479536951368604877540364006258837753923732162601803698040471552⟩,
  ⟨⟨⟨![2518, 2620, 2824, 3130, 6908], 5⟩, [⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨9, by decide⟩],
    14134775254479536951368604877540364006258837733951936357807552279322034176⟩,
  ⟨⟨⟨![2416, 2518, 2722, 3232, 7112], 5⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![524, 524, 524, 592, 1436], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨10, by decide⟩],
    14134775254479536951368604877540364006258837753758976986373636677691244544⟩,
  ⟨⟨⟨![5670, 5787, 6036, 6387, 19320], 12⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 456, 456, 603, 1629], 1⟩, ⟨![912, 912, 1059, 1059, 3258], 2⟩, ⟨![456, 505, 505, 505, 1629], 1⟩, ⟨![1971, 1971, 1971, 1971, 6516], 4⟩, ⟨![456, 456, 558, 558, 1572], 1⟩, ⟨![456, 524, 524, 524, 1572], 1⟩, ⟨![507, 507, 507, 507, 1572], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨68, 0⟩, ⟨68, 0⟩, ⟨87, 0⟩, ⟨49, 0⟩], ⟨134028, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨106, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134028, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134028, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0006 w150MassD5Chunk0006_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨0, by decide⟩],
    14134775254479536951368604877540362645129370070169878309968065099422760960⟩]

theorem w150D5Packet0010_fast : w150D5Packet0010.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0010_checked : w150D5Packet0010.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0010_fast

theorem w150D5Packet0010_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0010) 96745881600000000 10501697007 = true := by decide +kernel

def w150D5Packet0011 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6120, 6199, 6391, 6628, 21462], 13⟩, [⟨![456, 456, 456, 603, 1629], 1⟩, ⟨![456, 456, 456, 546, 1686], 1⟩, ⟨![456, 456, 501, 501, 1686], 1⟩, ⟨![456, 486, 486, 486, 1686], 1⟩, ⟨![957, 957, 957, 957, 3372], 2⟩, ⟨![912, 912, 1059, 1059, 3258], 2⟩, ⟨![456, 505, 505, 505, 1629], 1⟩, ⟨![1971, 1971, 1971, 1971, 6516], 4⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨68, 0⟩, ⟨30, 0⟩], ⟨93786, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨87, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨93786, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨46893, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨4, by decide⟩],
    14134775254479536951368604877540361964564636228292951383218850235886338048⟩,
  ⟨⟨⟨![6006, 6047, 6125, 6248, 22374], 13⟩, [⟨![456, 456, 456, 546, 1686], 1⟩, ⟨![456, 456, 456, 489, 1743], 1⟩, ⟨![912, 912, 945, 945, 3486], 2⟩, ⟨![456, 467, 467, 467, 1743], 1⟩, ⟨![1857, 1857, 1857, 1857, 6972], 4⟩, ⟨![456, 456, 501, 501, 1686], 1⟩, ⟨![456, 486, 486, 486, 1686], 1⟩, ⟨![957, 957, 957, 957, 3372], 2⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨49, 0⟩, ⟨11, 0⟩], ⟨55710, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨68, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨55710, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨87, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨55710, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨8, by decide⟩],
    14134775254479536951368604877540361624282269307354487919844242804118126592⟩,
  ⟨⟨⟨![4137, 4148, 4181, 4214, 15720], 9⟩, [⟨![456, 456, 456, 456, 1776], 1⟩, ⟨![456, 456, 456, 489, 1743], 1⟩, ⟨![912, 912, 945, 945, 3486], 2⟩, ⟨![456, 467, 467, 467, 1743], 1⟩, ⟨![1857, 1857, 1857, 1857, 6972], 4⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨9, by decide⟩],
    14134775254479536951368604877540361454141085846885256188156939088234020864⟩,
  ⟨⟨⟨![5060, 5180, 5240, 5328, 7992], 8⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩, ⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![642, 642, 642, 660, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11220⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11220⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 11220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨13, by decide⟩],
    14134775254479536951368417805330957152995628881915892804005244527597060096⟩]

theorem w150D5Packet0011_fast : w150D5Packet0011.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0011_checked : w150D5Packet0011.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0011_fast

theorem w150D5Packet0011_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0011) 96745881600000000 508835601 = true := by decide +kernel

def w150D5Packet0012 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7106, 7550, 7772, 7992, 12780], 12⟩, [⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![608, 608, 608, 660, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![642, 642, 642, 660, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11220⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16392, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨22356, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨124, 0⟩, ⟨209, 0⟩], ⟨247632, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 9⟩], ⟨0, 6048⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 3⟩, ⟨31, 0⟩, ⟨14, 0⟩], ⟨36204, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨0, 25⟩, ⟨9, 0⟩], ⟨22356, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 6048⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨25, by decide⟩],
    14134775254479536951368417805330870040709697121669246180105741994934927360⟩,
  ⟨⟨⟨![6688, 7360, 7696, 7992, 13464], 12⟩, [⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![604, 604, 604, 660, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![608, 608, 608, 660, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 3960⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨11880, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨32136, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨28, 0⟩], ⟨45996, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨37260, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩], ⟨32136, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨37, by decide⟩],
    14134775254479536951368417805330826484566731241545922867579529976300437504⟩]

theorem w150D5Packet0012_fast : w150D5Packet0012.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0012_checked : w150D5Packet0012.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0012_fast

theorem w150D5Packet0012_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0012) 96745881600000000 970776576 = true := by decide +kernel


end Goldbach.DS7.Finite
