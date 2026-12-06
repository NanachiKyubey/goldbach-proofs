import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part022
import Goldbach.DoubleSieve7Data150MassD5Part023
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0183 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6108, 7316, 8144, 10760, 10872], 12⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 9, 2, 3], ![0, 7, 9, 10, 3], ![0, 11, 6, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 5], [1, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80172, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 147⟩, ⟨0, 98⟩], ⟨0, 244896⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [5, 6, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨0, 26724⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 1, 1, 1], [5, 5, 6, 6, 1, 1, 1], [0, 7, 7, 1, 1, 1], [7, 7, 1, 1, 1], [8, 1, 1, 1], [1, 1, 1], [2, 2], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨19, by decide⟩],
    14134775254479525966440217190456413603809162986195194760225639674534690816⟩,
  ⟨⟨⟨![3549, 4059, 5196, 5706, 6690], 7⟩, [⟨![558, 558, 786, 786, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨22, by decide⟩],
    14134775254479525966440217190456239379239895604227667501423771544610406400⟩,
  ⟨⟨⟨![5070, 5682, 7004, 8512, 9732], 10⟩, [⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 2, 3, 4], ![0, 6, 2, 5, 4], ![0, 6, 7, 5, 4], ![0, 6, 7, 8, 5], ![0, 6, 8, 2, 5], ![0, 6, 8, 9, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 85512⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 93624⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 3, 4, 4], [3, 3, 4, 4], [4, 5, 5], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨6, by decide⟩],
    14134775254479525966440217190456239379239895614131187815706813743769845760⟩]

theorem w150D5Packet0183_fast : w150D5Packet0183.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0183_checked : w150D5Packet0183.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0183_fast

theorem w150D5Packet0183_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0183) 96745881600000000 12925165248 = true := by decide +kernel

def w150D5Packet0184 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3954, 4566, 6084, 6696, 7500], 8⟩, [⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1344⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨10, by decide⟩],
    14134775254479525966440217190456239379239895604227648611957857658215596032⟩,
  ⟨⟨⟨![9215, 10317, 13838, 16796, 18234], 19⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 8, 6, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 2, 4], ![0, 9, 10, 4, 11], ![0, 9, 3, 12, 11], ![0, 9, 3, 4, 11], ![0, 3, 4, 13, 11], ![0, 3, 13, 12, 11], ![0, 3, 13, 14, 12], ![0, 15, 6, 2, 5], ![0, 15, 6, 7, 5], ![0, 15, 9, 2, 5], ![0, 15, 9, 10, 2], ![0, 15, 16, 7, 5], ![0, 15, 16, 9, 5], ![0, 15, 9, 10, 11], ![0, 15, 9, 12, 11], ![0, 15, 13, 12, 11], ![0, 15, 13, 14, 12], ![0, 15, 16, 9, 12], ![0, 15, 16, 14, 12], ![0, 15, 16, 17, 14], ![0, 15, 18, 13, 14], ![0, 15, 18, 17, 14]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 40086⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 90246⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30690⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45990, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨47562, 0⟩⟩, [0, 1, 2, 3, 4], [11, 12, 13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨138174, 0⟩⟩, [0, 1, 2, 3, 4], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2598, 0⟩⟩, [0, 1, 2, 3, 4], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 4422054⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 88674⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2090⟩, ⟨0, 1904⟩, ⟨0, 935⟩], ⟨0, 3291084⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨37326, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨1045, 0⟩, ⟨1904, 0⟩, ⟨935, 0⟩], ⟨3291084, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨36, 0⟩, ⟨17, 0⟩], ⟨60924, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩], ⟨47928, 0⟩⟩, [5, 6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨74652, 0⟩⟩, [5, 6, 7, 8, 9, 10], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨969, 0⟩, ⟨1836, 0⟩, ⟨867, 0⟩], ⟨3141780, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1083⟩, ⟨0, 1007⟩, ⟨0, 1904⟩, ⟨0, 935⟩], ⟨0, 3291084⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨34200, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 106⟩, ⟨0, 0⟩], ⟨0, 133476⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨18696, 0⟩⟩, [11, 12, 13], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨2, 0⟩, ⟨36, 0⟩, ⟨17, 0⟩], ⟨60924, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨47724, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨0, 539⟩], ⟨0, 433596⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨1661, 0⟩, ⟨539, 0⟩, ⟨980, 0⟩, ⟨1100, 0⟩], ⟨2763480, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩], ⟨35652, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨0, 539⟩], ⟨0, 443628⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩, ⟨550, 0⟩], ⟨479280, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨191, 0⟩, ⟨187, 0⟩, ⟨340, 0⟩, ⟨289, 0⟩], ⟨699708, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩], ⟨41052, 0⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨193, 0⟩, ⟨187, 0⟩, ⟨340, 0⟩, ⟨340, 0⟩], ⟨746520, 0⟩⟩, [20, 21], [24, 25, 26]⟩,
      ⟨⟨![⟨209, 0⟩, ⟨209, 0⟩, ⟨380, 0⟩, ⟨374, 0⟩], ⟨825888, 0⟩⟩, [20, 21, 24], [26, 27, 28]⟩,
      ⟨⟨![⟨40, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨187, 0⟩], ⟨228012, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨170, 0⟩], ⟨186960, 0⟩⟩, [22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨40, 0⟩, ⟨187, 0⟩], ⟨219804, 0⟩⟩, [22, 23, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨15720, 0⟩⟩, [24, 25, 26], [27, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17124, 0⟩⟩, [27], [28]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [11, 15, 15, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24], [22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24], [25, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24], [26, 26, 24, 24, 24, 24, 24, 24, 24, 24, 24], [22, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24], [27, 28, 28, 29, 29, 29, 30, 30], [28, 28, 29, 29, 29, 30, 30], [31, 32, 32, 32, 33, 33], [32, 32, 32, 33, 33], [28, 30, 34, 34], [33, 34, 34], [34, 34], [35], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0133 w150MassD5Chunk0133_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0134 w150MassD5Chunk0134_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨5, by decide⟩],
    14134775254479525966440217190456239379239895614131168926240899857375035392⟩]

theorem w150D5Packet0184_fast : w150D5Packet0184.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0184_checked : w150D5Packet0184.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0184_fast

theorem w150D5Packet0184_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0184) 96745881600000000 21916409472 = true := by decide +kernel


end Goldbach.DS7.Finite
