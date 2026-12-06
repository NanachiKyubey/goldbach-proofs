import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0100 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 6027, 6409, 6776], 10⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 3, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 35⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 68280⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨25, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991146608176864121317009038632398138018391176249344⟩]

theorem w150D6Packet0100_fast : w150D6Packet0100.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0100_checked : w150D6Packet0100.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0100_fast

theorem w150D6Packet0100_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0100) 32651735040000000000000 176025600 = true := by decide +kernel


end Goldbach.DS7.Finite
