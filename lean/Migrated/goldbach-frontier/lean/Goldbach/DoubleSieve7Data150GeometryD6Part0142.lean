import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part035
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0142 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5301, 5781, 6270, 6543, 7035, 8670], 11⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 9, 4, 10], ![0, 6, 7, 9, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩], ⟨0, 27864⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 42372⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩], ⟨36432, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [2], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 56520⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27900⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0208 w150MassD6Chunk0208_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574190279515125465213041796696386467334899565167231178375168⟩]

theorem w150D6Packet0142_fast : w150D6Packet0142.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0142_checked : w150D6Packet0142.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0142_fast

theorem w150D6Packet0142_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0142) 32651735040000000000000 14108774400 = true := by decide +kernel


end Goldbach.DS7.Finite
