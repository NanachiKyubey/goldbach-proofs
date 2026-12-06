import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part111
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0374 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5782, 5864, 6028, 7838, 8092, 9596], 12⟩, [⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨12388, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660614322885869807097780905542361582861548654856370541059687717274724759361097302016⟩]

theorem w150D6Packet0374_fast : w150D6Packet0374.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0374_checked : w150D6Packet0374.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0374_fast

theorem w150D6Packet0374_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0374) 32651735040000000000000 34070546400 = true := by decide +kernel


end Goldbach.DS7.Finite
