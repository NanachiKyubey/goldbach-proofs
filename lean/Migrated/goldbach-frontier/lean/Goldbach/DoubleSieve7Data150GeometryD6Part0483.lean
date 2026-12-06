import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part137
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0483 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4176, 4212, 5796, 5952, 6000, 6264], 9⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 1, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨11, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499571717688579116510493404491275171190459370307584⟩,
  ⟨⟨⟨![4576, 5258, 6142, 6616, 6632, 6776], 10⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 90⟩, ⟨0, 0⟩], ⟨0, 112884⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 112884⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨16, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215156201921668539187588598289379862603427959464594993793990656⟩]

theorem w150D6Packet0483_fast : w150D6Packet0483.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0483_checked : w150D6Packet0483.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0483_fast

theorem w150D6Packet0483_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0483) 32651735040000000000000 2494310400 = true := by decide +kernel


end Goldbach.DS7.Finite
