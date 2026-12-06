import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part005
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0040 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2397, 3066, 3144, 3852, 5541], 5⟩, [⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨25, by decide⟩],
    14134775254479536951368277501173686274032155867462894970868374446360494080⟩,
  ⟨⟨⟨![2397, 3105, 3261, 3852, 5385], 5⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨26, by decide⟩],
    14134775254479536951368277501173686274032145726258093126604432797534781440⟩,
  ⟨⟨⟨![4668, 5220, 5745, 6918, 9849], 9⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 6, 2, 3, 4], ![0, 6, 5, 2, 4], ![0, 6, 7, 5, 2], ![0, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 54444⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49164⟩⟩, [2], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 34⟩], ⟨0, 32004⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5280⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨2, by decide⟩],
    14134775254479536951368277501173686274032145726258093145033162472734851072⟩,
  ⟨⟨⟨![2634, 3183, 3261, 3774, 5148], 5⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨3, by decide⟩],
    14134775254479536951368277501173686274029549567925305398507125350210732032⟩,
  ⟨⟨⟨![4017, 5046, 5202, 6132, 8403], 8⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 31512⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨7, by decide⟩],
    14134775254479536951368277501173686274029549577828825712790167549370171392⟩]

theorem w150D5Packet0040_fast : w150D5Packet0040.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0040_checked : w150D5Packet0040.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0040_fast

theorem w150D5Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0040) 96745881600000000 4749316416 = true := by decide +kernel

def w150D5Packet0041 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10969, 11760, 12139, 13372, 20160], 19⟩, [⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 8, 7], ![0, 5, 9, 8, 7], ![0, 10, 1, 3, 4], ![0, 10, 6, 3, 4], ![0, 10, 6, 7, 4], ![0, 10, 6, 8, 7], ![0, 10, 11, 8, 7], ![0, 10, 11, 12, 8], ![0, 10, 13, 6, 8], ![0, 10, 13, 12, 8], ![0, 14, 9, 8, 7], ![0, 14, 11, 8, 7], ![0, 14, 11, 12, 8]], [
      ⟨⟨![⟨0, 118⟩, ⟨0, 283⟩, ⟨0, 283⟩, ⟨0, 165⟩], ⟨0, 547020⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 35⟩, ⟨83, 0⟩, ⟨0, 35⟩], ⟨6900, 0⟩⟩, [0], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 118⟩, ⟨0, 271⟩, ⟨0, 271⟩, ⟨0, 271⟩], ⟨0, 603396⟩⟩, [0], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 26⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 89⟩, ⟨0, 89⟩, ⟨0, 72⟩], ⟨0, 186192⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨40, 0⟩, ⟨0, 0⟩], ⟨34380, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [1, 2, 3, 4, 5, 7, 8, 9, 12], [10, 11, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 43⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 55⟩, ⟨0, 38⟩, ⟨0, 38⟩], ⟨0, 98268⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 64⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨39, 0⟩, ⟨0, 55⟩], ⟨0, 67740⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨35, 0⟩, ⟨0, 67⟩], ⟨0, 75852⟩⟩, [6], [10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 51⟩, ⟨83, 0⟩, ⟨0, 35⟩], ⟨6900, 0⟩⟩, [6], [12, 13]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 188⟩, ⟨0, 35⟩], ⟨0, 187920⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 191⟩, ⟨95, 0⟩, ⟨0, 165⟩], ⟨0, 203220⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 243⟩, ⟨131, 0⟩, ⟨0, 209⟩], ⟨0, 248244⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 2⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨17190, 0⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨175, 0⟩, ⟨0, 165⟩], ⟨0, 134460⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [10, 15], [11, 16]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨0, 16⟩, ⟨188, 0⟩, ⟨35, 0⟩], ⟨187920, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [14], [15, 16]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [7, 8, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [10, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [11, 11, 11, 12, 12, 13, 13, 14, 14, 14], [15, 16, 6, 6, 17, 17, 14, 14, 14], [18, 6, 6, 17, 17, 14, 14, 14], [6, 6, 17, 17, 14, 14, 14], [19, 20, 20, 14, 14, 14], [20, 20, 14, 14, 14], [6, 14, 14, 14], [14, 14, 14], [21, 21], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨1, by decide⟩],
    14134775254479536951368277501173686274029549567925305416935855025410801664⟩]

theorem w150D5Packet0041_fast : w150D5Packet0041.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0041_checked : w150D5Packet0041.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0041_fast

theorem w150D5Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0041) 96745881600000000 5668831104 = true := by decide +kernel

def w150D5Packet0042 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8675, 9548, 10112, 12036, 17229], 16⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 1, 9, 4], ![0, 12, 8, 9, 4], ![0, 12, 8, 3, 4], ![0, 12, 8, 10, 9], ![0, 12, 1, 3, 4], ![0, 12, 1, 5, 3], ![0, 12, 13, 1, 9], ![0, 12, 13, 10, 9], ![0, 12, 1, 5, 6], ![0, 12, 13, 14, 1], ![0, 12, 13, 14, 15], ![0, 12, 14, 1, 6]], [
      ⟨⟨![⟨0, 715⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨883, 0⟩], ⟨230484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 4428⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨0, 59016⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 77604⟩⟩, [0, 1, 2], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨168, 0⟩, ⟨0, 272⟩, ⟨883, 0⟩], ⟨230484, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 72⟩], ⟨0, 56592⟩⟩, [3], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50940⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 71316⟩⟩, [3, 4, 5, 6, 7], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨23580, 0⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [4, 9], [6, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 34⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 38⟩], ⟨0, 29868⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨799, 0⟩, ⟨611, 0⟩, ⟨120, 0⟩, ⟨0, 0⟩], ⟨865980, 0⟩⟩, [8, 14], [9, 10, 11, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨611, 0⟩, ⟨52, 0⟩, ⟨799, 0⟩], ⟨1003272, 0⟩⟩, [8], [12, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [8], [14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 57732⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨8076, 0⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 799⟩, ⟨0, 136⟩, ⟨0, 188⟩], ⟨0, 1129212⟩⟩, [9, 10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 611⟩, ⟨0, 0⟩, ⟨0, 52⟩, ⟨799, 0⟩], ⟨252756, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨0, 799⟩, ⟨0, 84⟩, ⟨0, 799⟩], ⟨0, 1234200⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 747⟩, ⟨0, 851⟩, ⟨0, 136⟩, ⟨0, 136⟩], ⟨0, 1088340⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 1039⟩, ⟨0, 168⟩, ⟨0, 136⟩], ⟨0, 1319268⟩⟩, [16], [19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 28866⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨42228, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [12, 11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [13, 13, 13, 14, 14, 15, 15, 16, 16, 16, 16], [9, 10, 17, 17, 18, 18, 16, 16, 16, 16], [12, 17, 17, 18, 18, 16, 16, 16, 16], [17, 17, 18, 18, 16, 16, 16, 16], [19, 20, 20, 16, 16, 16, 16], [20, 20, 16, 16, 16, 16], [13, 16, 16, 16, 16], [16, 16, 16, 16], [21, 21, 22], [23, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨21, by decide⟩],
    14134775254479536951368277501173686274029549577828825731218897224570241024⟩,
  ⟨⟨⟨![3816, 4860, 5028, 6120, 8976], 8⟩, [⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨38172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨25, by decide⟩],
    14134775254479536951368277501173642717889189987339571658342162427726004224⟩]

theorem w150D5Packet0042_fast : w150D5Packet0042.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0042_checked : w150D5Packet0042.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0042_fast

theorem w150D5Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0042) 96745881600000000 6951134880 = true := by decide +kernel


end Goldbach.DS7.Finite
