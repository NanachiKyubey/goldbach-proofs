import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part029
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0125 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5712, 6279, 6963, 7224, 7524, 9498], 12⟩, [⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 7, 9, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 8, 7, 9, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 11, 7, 9, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨37746, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨61344, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨46836, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 61344⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩], ⟨46836, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 4, 2, 2, 2, 2], [3, 2, 2, 2, 2], [2, 2, 2, 2], [4, 4, 5], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0173 w150MassD6Chunk0173_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574202539479452392323908663472603669808368515080208647192576⟩]

theorem w150D6Packet0125_fast : w150D6Packet0125.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0125_checked : w150D6Packet0125.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0125_fast

theorem w150D6Packet0125_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0125) 32651735040000000000000 182586943800 = true := by decide +kernel


end Goldbach.DS7.Finite
