import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part090
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0326 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5904, 6388, 6756, 7304, 8092, 8756], 12⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24840, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨28188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 27984⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 28188⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0540 w150MassD6Chunk0540_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0540 w150MassD6Chunk0540_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627823978677857966278020379751017718246300467074786428100473182973067264⟩]

theorem w150D6Packet0326_fast : w150D6Packet0326.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0326_checked : w150D6Packet0326.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0326_fast

theorem w150D6Packet0326_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0326) 32651735040000000000000 430242067200 = true := by decide +kernel


end Goldbach.DS7.Finite
