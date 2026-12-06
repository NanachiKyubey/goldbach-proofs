import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part030
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0127 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4626, 5373, 5841, 5928, 6318, 7914], 10⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 46836⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 34⟩], ⟨0, 46836⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 26⟩, ⟨0, 34⟩], ⟨0, 80316⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42210⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236997421122116271627751618083506514428043935231379765198848⟩]

theorem w150D6Packet0127_fast : w150D6Packet0127.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0127_checked : w150D6Packet0127.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0127_fast

theorem w150D6Packet0127_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0127) 32651735040000000000000 131429077200 = true := by decide +kernel


end Goldbach.DS7.Finite
