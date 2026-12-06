import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part103
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0345 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5540, 5580, 5600, 5640, 6740, 6900], 10⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨12, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069694716083434333968404839705777678001209824247808⟩]

theorem w150D6Packet0345_fast : w150D6Packet0345.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0345_checked : w150D6Packet0345.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0345_fast

theorem w150D6Packet0345_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0345) 32651735040000000000000 48614400 = true := by decide +kernel


end Goldbach.DS7.Finite
