import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part081
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0292 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4850, 4916, 5048, 6534, 6660, 7992], 10⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 5616⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 11220⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨11, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055199685110286730754208879482533561497131417600⟩]

theorem w150D6Packet0292_fast : w150D6Packet0292.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0292_checked : w150D6Packet0292.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0292_fast

theorem w150D6Packet0292_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0292) 32651735040000000000000 45525175200 = true := by decide +kernel


end Goldbach.DS7.Finite
