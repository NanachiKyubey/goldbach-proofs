import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0045 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8300, 9576, 9612, 9648, 9668, 10796], 16⟩, [⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722716428516550614368984911281887103121523992234280077718753256607390250044196126720⟩]

theorem w150D6Packet0045_fast : w150D6Packet0045.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0045_checked : w150D6Packet0045.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0045_fast

theorem w150D6Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0045) 32651735040000000000000 32409600 = true := by decide +kernel


end Goldbach.DS7.Finite
