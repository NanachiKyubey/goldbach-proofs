import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0550 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4610, 4630, 6620, 6690, 6710, 6740], 10⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨1, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893727823391588445443333863702897047821745244864512⟩]

theorem w150D6Packet0550_fast : w150D6Packet0550.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0550_checked : w150D6Packet0550.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0550_fast

theorem w150D6Packet0550_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0550) 32651735040000000000000 24307200 = true := by decide +kernel


end Goldbach.DS7.Finite
