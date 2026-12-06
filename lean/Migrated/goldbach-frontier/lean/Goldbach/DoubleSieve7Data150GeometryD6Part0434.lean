import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part126
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0434 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2872, 2923, 2957, 3688, 4342, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620196427633101092682660333226312335989615362048⟩,
  ⟨⟨⟨![2923, 3025, 3110, 3535, 4189, 4818], 6⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620954652969851131175715022162594902100324384768⟩]

theorem w150D6Packet0434_fast : w150D6Packet0434.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0434_checked : w150D6Packet0434.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0434_fast

theorem w150D6Packet0434_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0434) 32651735040000000000000 414030301200 = true := by decide +kernel

def w150D6Packet0435 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6918, 7200, 7341, 8070, 9597, 11274], 14⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 8, 9, 2], ![0, 6, 7, 8, 10, 9], ![0, 6, 11, 7, 1, 2], ![0, 6, 11, 7, 9, 2], ![0, 6, 11, 12, 9, 2], ![0, 13, 7, 8, 1, 2], ![0, 13, 7, 8, 9, 2], ![0, 13, 7, 8, 10, 9], ![0, 13, 1, 2, 4, 5], ![0, 13, 8, 1, 2, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 111576⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 147768⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 47⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 139260⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨49, 0⟩, ⟨57, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨47, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨139260, 0⟩⟩, [7, 8, 9], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46420⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 100320⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [8, 8, 9, 10], [11, 9, 10], [9, 10], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620954827194422345659100998556940340853607497728⟩]

theorem w150D6Packet0435_fast : w150D6Packet0435.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0435_checked : w150D6Packet0435.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0435_fast

theorem w150D6Packet0435_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0435) 32651735040000000000000 928038108600 = true := by decide +kernel

def w150D6Packet0436 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6525, 6901, 7089, 7163, 8846, 10276], 13⟩, [⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 2, 9, 3], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 9, 3], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109038⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨218076, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 86⟩, ⟨0, 157⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 287028⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨218076, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320828181813550941093496954201055439514677249814892921797220577721712640⟩,
  ⟨⟨⟨![2787, 3025, 3127, 3178, 4682, 4801], 6⟩, [⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822882831500950964975687535759038334046558216985247744⟩]

theorem w150D6Packet0436_fast : w150D6Packet0436.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0436_checked : w150D6Packet0436.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0436_fast

theorem w150D6Packet0436_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0436) 32651735040000000000000 134242200000 = true := by decide +kernel


end Goldbach.DS7.Finite
