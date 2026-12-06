import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0318 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4652, 4836, 5956, 6140, 6740, 7676], 10⟩, [⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 24132⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 29760⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 29760⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0516 w150MassD6Chunk0516_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660851465084627830722058377903412956508494014902575563003869655766199344557109280768⟩]

theorem w150D6Packet0318_fast : w150D6Packet0318.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0318_checked : w150D6Packet0318.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0318_fast

theorem w150D6Packet0318_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0318) 32651735040000000000000 161340775200 = true := by decide +kernel


end Goldbach.DS7.Finite
