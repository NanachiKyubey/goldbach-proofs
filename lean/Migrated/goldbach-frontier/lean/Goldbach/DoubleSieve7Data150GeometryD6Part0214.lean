import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part047
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0214 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5604, 5628, 5712, 5736, 6624, 6696], 10⟩, [⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨35, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771765323264610367363967851711092216766832574464⟩,
  ⟨⟨⟨![3387, 3399, 3405, 3417, 3972, 4020], 6⟩, [⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨36, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771765497489181581847353828105437655520115687424⟩]

theorem w150D6Packet0214_fast : w150D6Packet0214.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0214_checked : w150D6Packet0214.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0214_fast

theorem w150D6Packet0214_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0214) 32651735040000000000000 181958400 = true := by decide +kernel


end Goldbach.DS7.Finite
