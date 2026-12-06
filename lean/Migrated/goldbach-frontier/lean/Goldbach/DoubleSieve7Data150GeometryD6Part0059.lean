import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part012
import Goldbach.DoubleSieve7Data150MassD6Part013
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0059 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4659, 5532, 5868, 6234, 6402, 7305], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 7164⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7164⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0072 w150MassD6Chunk0072_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951510523189816256670685366195896943739662237696⟩]

theorem w150D6Packet0059_fast : w150D6Packet0059.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0059_checked : w150D6Packet0059.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0059_fast

theorem w150D6Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0059) 32651735040000000000000 1712345767200 = true := by decide +kernel


end Goldbach.DS7.Finite
