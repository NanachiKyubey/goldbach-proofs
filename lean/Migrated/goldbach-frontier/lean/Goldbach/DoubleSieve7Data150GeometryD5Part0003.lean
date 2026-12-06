import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0003 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5946, 6510, 6972, 7164, 13008], 11⟩, [⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 642, 642, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 2, 5], ![0, 6, 7, 1, 5], ![0, 6, 7, 8, 5], ![0, 9, 1, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 8, 5], ![0, 9, 7, 1, 5], ![0, 9, 7, 8, 5]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 6⟩, ⟨0, 15⟩], ⟨0, 30600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 10200⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 13⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 20400⟩⟩, [2, 3, 4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 5580⟩⟩, [3, 5, 8], [4, 6, 7, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 5580⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨13, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨11160, 0⟩⟩, [6, 7], [8, 9]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2], [2, 2, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [4, 4, 5, 5], [6, 7, 7], [7, 7], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨35, by decide⟩],
    14134775254479536951368604877540383062068778383046520325841662131283427328⟩,
  ⟨⟨⟨![4554, 5622, 5712, 5844, 10668], 9⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨10200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10200⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨0, 5580⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨1, by decide⟩],
    14134775254479536951368604877540383062068778383046520916136909540035657728⟩,
  ⟨⟨⟨![3726, 4806, 5022, 5130, 10116], 8⟩, [⟨![456, 648, 648, 648, 1200], 1⟩, ⟨![456, 600, 600, 600, 1344], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨15192, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩], ⟨15192, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 15192⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨5, by decide⟩],
    14134775254479536951368604877540372173035643202804501832709621479605534720⟩]

theorem w150D5Packet0003_fast : w150D5Packet0003.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0003_checked : w150D5Packet0003.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0003_fast

theorem w150D5Packet0003_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0003) 96745881600000000 2432208384 = true := by decide +kernel

def w150D5Packet0004 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3801, 4456, 4822, 5005, 10716], 8⟩, [⟨![456, 598, 598, 598, 1350], 1⟩, ⟨![456, 600, 600, 600, 1344], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 28⟩], ⟨0, 52452⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 31⟩, ⟨0, 29⟩, ⟨0, 30⟩], ⟨0, 52452⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨17484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨9, by decide⟩],
    14134775254479536951368604877540372173035643202804501869594102427769896960⟩,
  ⟨⟨⟨![3852, 4752, 4968, 5202, 10026], 8⟩, [⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1548⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨0, 2⟩], ⟨7380, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 2⟩], ⟨7380, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨13, by decide⟩],
    14134775254479536951368604877540372173035643202649759327798948945243144192⟩,
  ⟨⟨⟨![2594, 2678, 2846, 3216, 6666], 5⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨14, by decide⟩],
    14134775254479536951368604877540372173035643836475059478798130641759109120⟩,
  ⟨⟨⟨![5499, 5976, 6510, 7023, 14592], 11⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 3], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 8], ![0, 5, 6, 7, 1], ![0, 5, 7, 9, 8], ![0, 7, 10, 9, 8]], [
      ⟨⟨![⟨6, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨41292, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨20646, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨31, 0⟩, ⟨29, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨9054, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨3, 0⟩], ⟨22626, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨1, 0⟩], ⟨0, 15894⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 0, 1], [2, 2, 2, 1, 3], [4, 5, 6, 3], [7, 6, 3], [6, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨21, by decide⟩],
    14134775254479536951368604877540372173035643202649759364683429893407506432⟩]

theorem w150D5Packet0004_fast : w150D5Packet0004.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0004_checked : w150D5Packet0004.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0004_fast

theorem w150D5Packet0004_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0004) 96745881600000000 6572119680 = true := by decide +kernel

def w150D5Packet0005 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4764, 5052, 5715, 5865, 11004], 9⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![558, 558, 642, 642, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9240⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨10980, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩], ⟨15600, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0002 w150MassD5Chunk0002_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨3, by decide⟩],
    14134775254479536951368604877540372173035633061444956911668489562865270784⟩,
  ⟨⟨⟨![6048, 6936, 7545, 7785, 14886], 12⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 5], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 8, 6], ![0, 10, 8, 5, 6], ![0, 10, 8, 9, 5]], [
      ⟨⟨![⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 47040⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 12600⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 28⟩, ⟨0, 14⟩], ⟨0, 37800⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨6264, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 28368⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 9⟩, ⟨0, 19⟩, ⟨0, 5⟩], ⟨0, 28296⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩], ⟨1452, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 9432⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 4⟩], ⟨0, 17412⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 10884⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 24⟩], ⟨0, 47160⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [10, 11, 11], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨15, by decide⟩],
    14134775254479536951368604877540372173035633061444957501963736971617501184⟩]

theorem w150D5Packet0005_fast : w150D5Packet0005.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0005_checked : w150D5Packet0005.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0005_fast

theorem w150D5Packet0005_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0005) 96745881600000000 3122561664 = true := by decide +kernel


end Goldbach.DS7.Finite
