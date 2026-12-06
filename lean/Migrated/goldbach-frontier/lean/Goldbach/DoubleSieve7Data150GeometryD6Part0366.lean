import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part109
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0366 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4652, 5028, 5212, 6324, 6740, 8044], 10⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 9, 5], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨35388, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩], ⟨37212, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0651 w150MassD6Chunk0651_checked ⟨19, by decide⟩],
    161390602950985728260060282036118072660614322885869807150437051376640176211221292544558737001208082931195387369356263424⟩]

theorem w150D6Packet0366_fast : w150D6Packet0366.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0366_checked : w150D6Packet0366.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0366_fast

theorem w150D6Packet0366_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0366) 32651735040000000000000 161340775200 = true := by decide +kernel


end Goldbach.DS7.Finite
