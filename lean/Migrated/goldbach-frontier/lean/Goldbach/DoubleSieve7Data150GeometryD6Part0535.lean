import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part155
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0535 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4596, 4620, 6576, 6724, 6736, 6748], 10⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 3, 6, 5], ![0, 8, 9, 2, 6, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨13, by decide⟩],
    161390602950985728260057078055564191296202156949580950181558022342799403007438618655065220294629902557043792819594985472⟩]

theorem w150D6Packet0535_fast : w150D6Packet0535.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0535_checked : w150D6Packet0535.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0535_fast

theorem w150D6Packet0535_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0535) 32651735040000000000000 5760000 = true := by decide +kernel


end Goldbach.DS7.Finite
