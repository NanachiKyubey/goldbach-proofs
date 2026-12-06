import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0051 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3231, 3270, 4360, 4438, 4477, 5424], 7⟩, [⟨![456, 456, 634, 634, 634, 786], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨17, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567517762401429633190473781930990509989309012593432911151104⟩,
  ⟨⟨⟨![3257, 3296, 4334, 4412, 4477, 5424], 7⟩, [⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨18, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567517738456186807160960370081818210770450385033503772246016⟩,
  ⟨⟨⟨![3296, 3335, 4295, 4412, 4438, 5424], 7⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨19, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723482905880809172475386460247411649349458782935861824585728⟩]

theorem w150D6Packet0051_fast : w150D6Packet0051.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0051_checked : w150D6Packet0051.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0051_fast

theorem w150D6Packet0051_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0051) 32651735040000000000000 81201779100 = true := by decide +kernel

def w150D6Packet0052 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5882, 5939, 7286, 7352, 7405, 9336], 12⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![951, 951, 1242, 1242, 1242, 1572], 2⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨25, 0⟩], ⟨0, 14148⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 14148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0067 w150MassD6Chunk0067_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056695245932142418703631552579002363243823639815585938800640⟩,
  ⟨⟨⟨![3576, 3594, 4155, 4182, 4209, 5484], 7⟩, [⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![507, 507, 600, 600, 600, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056695245932142418877856123793485749220217985254339221913600⟩,
  ⟨⟨⟨![2762, 2879, 3674, 3752, 3895, 4638], 6⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0068 w150MassD6Chunk0068_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567516972208416374216531190908304635615858575663942680444928⟩]

theorem w150D6Packet0052_fast : w150D6Packet0052.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0052_checked : w150D6Packet0052.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0052_fast

theorem w150D6Packet0052_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0052) 32651735040000000000000 135336298500 = true := by decide +kernel


end Goldbach.DS7.Finite
