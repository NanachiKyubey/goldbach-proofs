import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part056
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0234 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4644, 4812, 6012, 6180, 6660, 7692], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨13, by decide⟩],
    161390602950985728260060282036149901347981691429725775185939774437179385702145045156491752698390817974008146693143396352⟩]

theorem w150D6Packet0234_fast : w150D6Packet0234.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0234_checked : w150D6Packet0234.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0234_fast

theorem w150D6Packet0234_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0234) 32651735040000000000000 339494133600 = true := by decide +kernel


end Goldbach.DS7.Finite
