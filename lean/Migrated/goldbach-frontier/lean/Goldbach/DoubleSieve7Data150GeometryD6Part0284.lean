import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part078
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0284 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4644, 5076, 5244, 6348, 6660, 8028], 10⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨19, by decide⟩],
    161390602950985728260060282036149901347744549230967751614318447910406605404872322798474926695729245139004189505390379008⟩]

theorem w150D6Packet0284_fast : w150D6Packet0284.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0284_checked : w150D6Packet0284.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0284_fast

theorem w150D6Packet0284_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0284) 32651735040000000000000 339494133600 = true := by decide +kernel


end Goldbach.DS7.Finite
