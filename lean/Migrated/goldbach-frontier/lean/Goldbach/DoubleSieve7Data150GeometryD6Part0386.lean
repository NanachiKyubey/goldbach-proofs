import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part113
import Goldbach.DoubleSieve7Data150MassD6Part114
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0386 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7435, 7758, 7843, 8778, 10923, 11263], 15⟩, [⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 2, 8, 5], ![0, 6, 7, 2, 9, 8], ![0, 6, 7, 2, 10, 9], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 3, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 786⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 786⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1], [2, 2, 2, 2, 3, 3, 3], [4, 4, 4, 3, 3, 3], [5, 6, 3, 3, 3], [7, 3, 3, 3], [3, 3, 3], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858490027691106051238455479924561696324557813142358360542079117950976⟩,
  ⟨⟨⟨![4022, 4124, 4260, 4549, 5676, 6169], 8⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 6, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078858490027691106051238456238149898446363050867831294643108189826973696⟩]

theorem w150D6Packet0386_fast : w150D6Packet0386.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0386_checked : w150D6Packet0386.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0386_fast

theorem w150D6Packet0386_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0386) 32651735040000000000000 1168485516720 = true := by decide +kernel

def w150D6Packet0387 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6091, 6271, 6361, 6818, 8321, 9338], 12⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 4, 8], ![0, 6, 7, 9, 2, 4], ![0, 6, 7, 9, 10, 4], ![0, 6, 2, 3, 4, 8], ![0, 2, 3, 4, 11, 5], ![0, 2, 3, 4, 11, 8]], [
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨147768, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨111576, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨122, 0⟩, ⟨114, 0⟩, ⟨63, 0⟩], ⟨286320, 0⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨57624, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 20⟩, ⟨0, 12⟩, ⟨39, 0⟩], ⟨708, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1], [2, 2, 2, 3, 4, 4], [5, 5, 6, 4, 4], [7, 6, 4, 4], [6, 4, 4], [4, 4], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0679 w150MassD6Chunk0679_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858490027691106051238456238324123017577534253807688988546943110086656⟩,
  ⟨⟨⟨![4985, 5393, 5444, 5648, 7214, 7316], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912078851750041024318391286866436501991335799523268874873075123006061150208⟩]

theorem w150D6Packet0387_fast : w150D6Packet0387.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0387_checked : w150D6Packet0387.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0387_fast

theorem w150D6Packet0387_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0387) 32651735040000000000000 406600744680 = true := by decide +kernel


end Goldbach.DS7.Finite
