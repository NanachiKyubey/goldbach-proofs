import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part130
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0455 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4823, 4839, 4855, 6353, 6776, 8354], 10⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨87744, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265481539290733699188867801501448363157072379904⟩]

theorem w150D6Packet0455_fast : w150D6Packet0455.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0455_checked : w150D6Packet0455.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0455_fast

theorem w150D6Packet0455_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0455) 32651735040000000000000 455270400 = true := by decide +kernel


end Goldbach.DS7.Finite
