import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part023
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0095 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6384, 6408, 7032, 7470, 7770, 8136], 12⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 6, 3, 4], ![0, 1, 8, 2, 9, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 6, 3], ![0, 10, 11, 2, 9, 5], ![0, 10, 1, 2, 9, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 7, 4]], [
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [0, 4, 8], [1, 2, 5, 9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨68280, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [3, 7], [4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 68280⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 4, 2, 2, 2, 2], [0, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [4, 4], [0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0133 w150MassD6Chunk0133_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639896979636122035058957476441877198821491822559232⟩]

theorem w150D6Packet0095_fast : w150D6Packet0095.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0095_checked : w150D6Packet0095.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0095_fast

theorem w150D6Packet0095_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0095) 32651735040000000000000 6482534400 = true := by decide +kernel


end Goldbach.DS7.Finite
