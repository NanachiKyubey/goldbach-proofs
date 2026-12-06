import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part084
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0306 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5940, 6408, 7104, 7572, 8076, 8100], 12⟩, [⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 11, 7, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5]], [
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨38484, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨44, 0⟩, ⟨0, 1⟩], ⟨46728, 0⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨1, 0⟩], ⟨0, 46728⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨0, 43⟩], ⟨0, 76080⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 76968⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨76080, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476655365238301576556158960777476667342480905940762624⟩]

theorem w150D6Packet0306_fast : w150D6Packet0306.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0306_checked : w150D6Packet0306.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0306_fast

theorem w150D6Packet0306_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0306) 32651735040000000000000 2180160000 = true := by decide +kernel


end Goldbach.DS7.Finite
