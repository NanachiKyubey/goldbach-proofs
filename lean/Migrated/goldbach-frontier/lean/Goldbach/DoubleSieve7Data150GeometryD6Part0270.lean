import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0270 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 5776, 6660, 6776], 10⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132759306116356288937619996307982520414119108018176⟩]

theorem w150D6Packet0270_fast : w150D6Packet0270.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0270_checked : w150D6Packet0270.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0270_fast

theorem w150D6Packet0270_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0270) 32651735040000000000000 55296000 = true := by decide +kernel


end Goldbach.DS7.Finite
