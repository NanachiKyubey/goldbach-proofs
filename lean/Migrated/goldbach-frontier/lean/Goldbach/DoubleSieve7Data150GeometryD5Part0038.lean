import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part004
import Goldbach.DoubleSieve7Data150MassD5Part005
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0038 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3660, 3668, 5272, 5392, 10808], 8⟩, [⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6492⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 1992⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 1992⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨25, by decide⟩],
    14134775254479536951368324269225999195157467218941660598514725072442228736⟩,
  ⟨⟨⟨![4812, 5002, 5382, 6744, 14060], 10⟩, [⟨![456, 456, 456, 672, 1560], 1⟩, ⟨![456, 456, 456, 676, 1556], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩, ⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨0, by decide⟩],
    14134775254479536951368324269225996472898542646271095460033862738642993152⟩,
  ⟨⟨⟨![3179, 3245, 3278, 3864, 4434], 5⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![638, 638, 638, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨1, by decide⟩],
    14134775254479536951368277501174296060031071889651755912793142283122769920⟩,
  ⟨⟨⟨![5016, 5160, 5232, 6144, 7248], 8⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![634, 634, 634, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![638, 638, 638, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩], ⟨31140, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨5, by decide⟩],
    14134775254479536951368277501173947610887344848665169417195132152474238976⟩,
  ⟨⟨⟨![3118, 3196, 3235, 3852, 4599], 5⟩, [⟨![634, 634, 634, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨6, by decide⟩],
    14134775254479536951368277501173773386315481328171876169396127087149973504⟩]

theorem w150D5Packet0038_fast : w150D5Packet0038.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0038_checked : w150D5Packet0038.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0038_fast

theorem w150D5Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0038) 96745881600000000 661130336 = true := by decide +kernel

def w150D5Packet0039 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3066, 3144, 3261, 3852, 4677], 5⟩, [⟨![582, 582, 660, 786, 990], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨7, by decide⟩],
    14134775254479536951368277501173773386315481328171951727259848603426881536⟩,
  ⟨⟨⟨![4599, 5046, 5202, 6132, 7821], 8⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 60840⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 47478⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 9⟩, ⟨0, 13⟩], ⟨0, 33618⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨11, by decide⟩],
    14134775254479536951368277501173773386315481328171952022406627882872864768⟩,
  ⟨⟨⟨![8492, 8751, 9032, 10188, 13937], 14⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 9, 6, 5, 4], ![0, 9, 7, 5, 4], ![0, 9, 7, 8, 4], ![0, 9, 10, 6, 4], ![0, 9, 10, 8, 4], ![0, 9, 10, 11, 8]], [
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩], ⟨0, 98964⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 33⟩, ⟨0, 78⟩], ⟨0, 147108⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨63, 0⟩], ⟨42588, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨67, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨22, 0⟩, ⟨0, 18⟩], ⟨0, 12168⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 67⟩, ⟨67, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨0, 9⟩], ⟨0, 6084⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [0, 4, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7], [8, 9, 9, 9], [9, 9, 9], [10, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨23, by decide⟩],
    14134775254479536951368277501173773386315481328171952040835357558072934400⟩,
  ⟨⟨⟨![2319, 3144, 3222, 3852, 5463], 5⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨24, by decide⟩],
    14134775254479536951368277501173686274032155867462894952439644771160424448⟩]

theorem w150D5Packet0039_fast : w150D5Packet0039.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0039_checked : w150D5Packet0039.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0039_fast

theorem w150D5Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0039) 96745881600000000 4103000000 = true := by decide +kernel


end Goldbach.DS7.Finite
