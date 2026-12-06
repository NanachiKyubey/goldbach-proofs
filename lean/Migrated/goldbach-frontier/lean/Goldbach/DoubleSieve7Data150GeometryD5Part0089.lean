import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0089 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3712, 3808, 4000, 8304, 8976], 8⟩, [⟨![456, 456, 456, 1116, 1116], 1⟩, ⟨![456, 456, 456, 1104, 1128], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩, ⟨![456, 456, 558, 1014, 1116], 1⟩, ⟨![456, 507, 507, 1014, 1116], 1⟩, ⟨![490, 490, 490, 1014, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13332, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0061 w150MassD5Chunk0061_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨0, by decide⟩],
    14134775254479536951368233656124522790801644530426930912532357896470528000⟩,
  ⟨⟨⟨![3684, 3738, 3846, 8220, 9312], 8⟩, [⟨![456, 456, 456, 1104, 1128], 1⟩, ⟨![456, 456, 456, 1032, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩, ⟨![456, 456, 546, 1014, 1128], 1⟩, ⟨![456, 501, 501, 1014, 1128], 1⟩, ⟨![486, 486, 486, 1014, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨4, by decide⟩],
    14134775254479536951368233656124501012730161590365269256557482263304994816⟩,
  ⟨⟨⟨![2286, 2295, 2313, 5088, 6018], 5⟩, [⟨![456, 456, 456, 1014, 1218], 1⟩, ⟨![456, 456, 456, 1032, 1200], 1⟩, ⟨![456, 456, 474, 1014, 1200], 1⟩, ⟨![456, 465, 465, 1014, 1200], 1⟩, ⟨![462, 462, 462, 1014, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨5, by decide⟩],
    14134775254479536951368233656124490123694420120334438428570044446722228224⟩,
  ⟨⟨⟨![5643, 5841, 5976, 6012, 8928], 9⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11220⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨11, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨11, by decide⟩],
    14134775254479530674266682418650193317206205674249476701649800063562547200⟩]

theorem w150D5Packet0089_fast : w150D5Packet0089.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0089_checked : w150D5Packet0089.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0089_fast

theorem w150D5Packet0089_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0089) 96745881600000000 478384704 = true := by decide +kernel

def w150D5Packet0090 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6867, 7569, 7968, 8016, 12780], 12⟩, [⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16392, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨22356, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨28, 0⟩, ⟨0, 19⟩], ⟨6048, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨94, 0⟩, ⟨26, 0⟩, ⟨247, 0⟩], ⟨257976, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 9⟩], ⟨0, 6048⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 12⟩, ⟨0, 165⟩, ⟨56, 0⟩], ⟨0, 45924⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨23, by decide⟩],
    14134775254479530674266682418650106204920273914002830077750297530900414464⟩,
  ⟨⟨⟨![6354, 7398, 7968, 8016, 13464], 12⟩, [⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨11880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨32136, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨8736, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨48480, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨26040, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨35, by decide⟩],
    14134775254479530674266682418650062648777308033879506765224085512265924608⟩]

theorem w150D5Packet0090_fast : w150D5Packet0090.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0090_checked : w150D5Packet0090.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0090_fast

theorem w150D5Packet0090_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0090) 96745881600000000 290760192 = true := by decide +kernel


end Goldbach.DS7.Finite
