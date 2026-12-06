import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part060
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0245 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6408, 7840, 8528, 8872, 9264, 9488], 14⟩, [⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 2, 7, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 1, 8, 3, 6], ![0, 10, 11, 1, 4, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 113796⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 113796⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 2, 5], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985904740722618540916549481732418241776756300289173583036416000⟩]

theorem w150D6Packet0245_fast : w150D6Packet0245.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0245_checked : w150D6Packet0245.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0245_fast

theorem w150D6Packet0245_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0245) 32651735040000000000000 11367628800 = true := by decide +kernel


end Goldbach.DS7.Finite
