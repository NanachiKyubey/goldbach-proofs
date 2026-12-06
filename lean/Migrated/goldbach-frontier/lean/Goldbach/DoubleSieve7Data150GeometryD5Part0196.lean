import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0196 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2331, 2433, 4083, 4185, 4968], 5⟩, [⟨![456, 456, 837, 837, 1014], 1⟩, ⟨![456, 456, 888, 888, 912], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨9, by decide⟩],
    14134775254479525181802500267121143899766217713173018029173918928994304000⟩,
  ⟨⟨⟨![2331, 2433, 3981, 4083, 5172], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 837, 837, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨10, by decide⟩],
    14134775254479525181802500267121056787480285952926371405274416396332171264⟩,
  ⟨⟨⟨![4239, 4509, 7344, 8136, 8172], 9⟩, [⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨55824, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨44124, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨54000, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42300, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨16, by decide⟩],
    14134775254479525181802488575108219477114735604187498430981317117234642944⟩,
  ⟨⟨⟨![3732, 3900, 6456, 7248, 7464], 8⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![456, 456, 876, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨10128, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨20, by decide⟩],
    14134775254479525181802488575108045252542872083694205183182312051910377472⟩,
  ⟨⟨⟨![2319, 2397, 4008, 4599, 4677], 5⟩, [⟨![456, 456, 786, 951, 951], 1⟩, ⟨![456, 456, 864, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨21, by decide⟩],
    14134775254479525181802482729101495928931199268954874318050233428180205568⟩]

theorem w150D5Packet0196_fast : w150D5Packet0196.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0196_checked : w150D5Packet0196.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0196_fast

theorem w150D5Packet0196_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0196) 96745881600000000 1948377888 = true := by decide +kernel

def w150D5Packet0197 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4992, 5304, 5328, 5352, 7824], 8⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![660, 672, 672, 672, 924], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨25, by decide⟩],
    14134775043854947337152309022814137949865341036459285900551577554940592128⟩,
  ⟨⟨⟨![4296, 5304, 5328, 5352, 8520], 8⟩, [⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16392, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨29, by decide⟩],
    14134775043854947337152309022814050837579409276212639276652075022278459392⟩,
  ⟨⟨⟨![3840, 5304, 5328, 5352, 8976], 8⟩, [⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨33, by decide⟩],
    14134775043854947337152309022814007281436443396089315964125863003643969536⟩,
  ⟨⟨⟨![2376, 3312, 3324, 3336, 5652], 5⟩, [⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨34, by decide⟩],
    14134775043854947337152309022813985503364960456027654308150987370478436352⟩,
  ⟨⟨⟨![2352, 3312, 3324, 3348, 5664], 5⟩, [⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨35, by decide⟩],
    14134775043854947337152309022813985503364960465931174622434029569637875712⟩]

theorem w150D5Packet0197_fast : w150D5Packet0197.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0197_checked : w150D5Packet0197.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0197_fast

theorem w150D5Packet0197_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0197) 96745881600000000 31850496 = true := by decide +kernel


end Goldbach.DS7.Finite
