import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0516 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5994, 6018, 8556, 8604, 8756, 8872], 13⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 2, 8, 9, 10], ![0, 1, 2, 7, 9, 10], ![0, 1, 2, 7, 6, 10], ![0, 11, 1, 8, 9, 10], ![0, 12, 2, 8, 9, 10], ![0, 12, 2, 7, 9, 10], ![0, 12, 2, 7, 6, 10], ![0, 12, 11, 8, 9, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 10092⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 5612⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨67, by decide⟩],
    161390602950985728260058146049082151750769070062917987821160376940464995664014823655428706147241863549504958232342298624⟩]

theorem w150D6Packet0516_fast : w150D6Packet0516.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0516_checked : w150D6Packet0516.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0516_fast

theorem w150D6Packet0516_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0516) 32651735040000000000000 96998400 = true := by decide +kernel


end Goldbach.DS7.Finite
