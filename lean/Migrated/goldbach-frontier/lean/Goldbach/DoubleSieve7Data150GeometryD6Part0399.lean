import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part116
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0399 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4764, 5342, 5546, 5920, 7163, 7265], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0694 w150MassD6Chunk0694_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317286351912078858486723826487054751526675999684390037621769331153000821212567306240⟩]

theorem w150D6Packet0399_fast : w150D6Packet0399.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0399_checked : w150D6Packet0399.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0399_fast

theorem w150D6Packet0399_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0399) 32651735040000000000000 662448481920 = true := by decide +kernel


end Goldbach.DS7.Finite
