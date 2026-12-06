import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0056 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5431, 5449, 6862, 7454, 14404], 11⟩, [⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 2, 3, 4], ![0, 8, 5, 3, 4], ![0, 8, 5, 6, 3], ![0, 8, 7, 3, 4], ![0, 8, 9, 6, 3], ![0, 8, 9, 7, 3], ![0, 8, 9, 7, 10]], [
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 195⟩, ⟨0, 202⟩, ⟨0, 202⟩], ⟨0, 355788⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 1⟩], ⟨0, 9612⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 203⟩, ⟨0, 1⟩, ⟨0, 202⟩, ⟨0, 0⟩], ⟨0, 226548⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 33⟩, ⟨0, 70⟩, ⟨0, 34⟩], ⟨0, 100260⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 11640⟩⟩, [4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 203⟩, ⟨0, 1⟩, ⟨0, 202⟩, ⟨0, 102⟩], ⟨0, 295500⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 101⟩, ⟨0, 49⟩], ⟨0, 144570⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2910⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 101⟩, ⟨0, 51⟩], ⟨0, 147750⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4, 4], [3, 5, 6, 6, 6], [5, 6, 6, 6], [7, 7, 7], [8, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨14, by decide⟩],
    14134775254479536951368277501173610050781955436042429091451814990892236800⟩,
  ⟨⟨⟨![5562, 5722, 5802, 6834, 12080], 10⟩, [⟨![1724, 1724, 1724, 2028, 3600], 3⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 23796⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨18, by decide⟩],
    14134775254479536951368277501173610050779359287613009934730371756187451392⟩,
  ⟨⟨⟨![4912, 5156, 5302, 6108, 10922], 9⟩, [⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 3], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨25, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨30804, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 25⟩], ⟨0, 45000⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨14196, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 35400⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨24, by decide⟩],
    14134775254479536951368277501173610050779359287613161050457821385811034112⟩]

theorem w150D5Packet0056_fast : w150D5Packet0056.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0056_checked : w150D5Packet0056.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0056_fast

theorem w150D5Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0056) 96745881600000000 102752320 = true := by decide +kernel

def w150D5Packet0057 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4296, 4648, 4664, 5424, 9768], 8⟩, [⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 2⟩, ⟨0, 25⟩, ⟨0, 25⟩], ⟨0, 45000⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 2⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨28, by decide⟩],
    14134775254479536951368277501173610050779359287613161640753068794563264512⟩,
  ⟨⟨⟨![2790, 2798, 2806, 3388, 6218], 5⟩, [⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨29, by decide⟩],
    14134775254479536951368277501173610050779359287613161677637549742727626752⟩,
  ⟨⟨⟨![5362, 5666, 6274, 7442, 14856], 11⟩, [⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![524, 524, 524, 678, 1350], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 2], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨103, 0⟩, ⟨103, 0⟩, ⟨0, 0⟩], ⟨160548, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨80274, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0039 w150MassD5Chunk0039_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨3, by decide⟩],
    14134775254479536951368277501173604606264095476057115617408008804578099200⟩]

theorem w150D5Packet0057_fast : w150D5Packet0057.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0057_checked : w150D5Packet0057.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0057_fast

theorem w150D5Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0057) 96745881600000000 6056704 = true := by decide +kernel

def w150D5Packet0058 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8134, 8519, 9289, 12158, 23100], 17⟩, [⟨![456, 456, 552, 786, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![524, 524, 524, 678, 1350], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 456, 534, 786, 1368], 1⟩, ⟨![456, 495, 495, 786, 1368], 1⟩, ⟨![482, 482, 482, 786, 1368], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩, ⟨![456, 504, 504, 786, 1350], 1⟩, ⟨![488, 488, 488, 786, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 8, 9, 10], ![0, 7, 11, 9, 10], ![0, 7, 11, 12, 10], ![0, 13, 3, 4, 5], ![0, 13, 3, 6, 5], ![0, 13, 11, 6, 5], ![0, 13, 11, 12, 5], ![0, 13, 14, 4, 5], ![0, 13, 14, 12, 10], ![0, 13, 14, 12, 5], ![0, 13, 11, 9, 10], ![0, 13, 11, 12, 10], ![0, 7, 1, 6, 5], ![0, 7, 11, 6, 5], ![0, 7, 11, 12, 5]], [
      ⟨⟨![⟨0, 926⟩, ⟨0, 917⟩, ⟨0, 935⟩, ⟨0, 918⟩], ⟨0, 2078076⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 6⟩], ⟨0, 14964⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 11, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12576⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 54⟩], ⟨0, 122964⟩⟩, [0, 1, 2, 6, 7, 10], [8, 9, 12, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 953⟩, ⟨0, 917⟩, ⟨0, 935⟩, ⟨0, 918⟩], ⟨0, 2090388⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨880, 0⟩, ⟨1045, 0⟩, ⟨715, 0⟩, ⟨598, 0⟩], ⟨1742508, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩], ⟨35712, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨116676, 0⟩⟩, [3, 4, 5, 11], [12, 15, 16, 17]⟩,
      ⟨⟨![⟨1210, 0⟩, ⟨715, 0⟩, ⟨715, 0⟩, ⟨598, 0⟩], ⟨1742508, 0⟩⟩, [4, 13], [5, 14]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 76956⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12576⟩⟩, [6, 7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨0, 935⟩, ⟨0, 935⟩, ⟨0, 782⟩], ⟨0, 1883172⟩⟩, [8, 16], [9, 17]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 46⟩], ⟨0, 116676⟩⟩, [8, 9], [13, 14]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 35712⟩⟩, [10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2365⟩, ⟨0, 2805⟩, ⟨0, 2346⟩], ⟨0, 5649516⟩⟩, [15], [16, 17]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [9, 3, 3, 10, 10, 10, 1, 1, 11, 11, 11], [3, 3, 10, 10, 10, 1, 1, 11, 11, 11], [12, 13, 13, 13, 14, 14, 11, 11, 11], [13, 13, 13, 14, 14, 11, 11, 11], [1, 3, 15, 15, 11, 11, 11], [7, 15, 15, 11, 11, 11], [15, 15, 11, 11, 11], [8, 11, 11, 11], [11, 11, 11], [16, 16], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨21, by decide⟩],
    14134775254479536951368277501173604606264095495864156245974093202947309568⟩,
  ⟨⟨⟨![3652, 4061, 4871, 5412, 10804], 8⟩, [⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![456, 558, 558, 678, 1350], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨102, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨0, 0⟩], ⟨114948, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨0, 0⟩], ⟨160548, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨25, by decide⟩],
    14134775254479536951368277501173604606264094842231815503293308056226496512⟩,
  ⟨⟨⟨![2283, 2285, 3298, 3382, 6752], 5⟩, [⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 660, 678, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0040 w150MassD5Chunk0040_checked ⟨26, by decide⟩],
    14134775254479536951368277501173604606264084701027013677458096082600853504⟩]

theorem w150D5Packet0058_fast : w150D5Packet0058.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0058_checked : w150D5Packet0058.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0058_fast

theorem w150D5Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0058) 96745881600000000 2010841280 = true := by decide +kernel


end Goldbach.DS7.Finite
