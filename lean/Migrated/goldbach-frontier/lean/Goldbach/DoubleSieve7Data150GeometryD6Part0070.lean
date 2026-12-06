import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0070 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5341, 5956, 6112, 6857, 7065, 8269], 11⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960704108479994869550638273051526879591075414016⟩]

theorem w150D6Packet0070_fast : w150D6Packet0070.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0070_checked : w150D6Packet0070.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0070_fast

theorem w150D6Packet0070_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0070) 32651735040000000000000 606306617280 = true := by decide +kernel


end Goldbach.DS7.Finite
