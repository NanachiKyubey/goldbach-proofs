import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0268 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5544, 5580, 5634, 5670, 6660, 6912], 10⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781510435975175523932544874782792209222083746463744⟩,
  ⟨⟨⟨![5506, 5670, 5686, 5702, 6660, 6776], 10⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨14, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962129837016465540836080994738146132378115321937002496⟩]

theorem w150D6Packet0268_fast : w150D6Packet0268.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0268_checked : w150D6Packet0268.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0268_fast

theorem w150D6Packet0268_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0268) 32651735040000000000000 923097600 = true := by decide +kernel


end Goldbach.DS7.Finite
