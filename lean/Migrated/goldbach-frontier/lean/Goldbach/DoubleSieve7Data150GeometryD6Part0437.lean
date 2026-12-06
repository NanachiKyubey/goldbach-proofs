import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part126
import Goldbach.DoubleSieve7Data150MassD6Part127
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0437 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3243, 3413, 3515, 3872, 5366, 5791], 7⟩, [⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 228⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754504225626781523943090018140384929395259736064⟩,
  ⟨⟨⟨![2787, 2838, 2940, 3501, 4614, 4920], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885753790601780428544161017200184188857014156263424⟩,
  ⟨⟨⟨![3699, 3818, 4073, 4379, 6050, 6781], 8⟩, [⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754548827117178582654071889120471423124865286144⟩]

theorem w150D6Packet0437_fast : w150D6Packet0437.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0437_checked : w150D6Packet0437.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0437_fast

theorem w150D6Packet0437_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0437) 32651735040000000000000 4968363614400 = true := by decide +kernel


end Goldbach.DS7.Finite
