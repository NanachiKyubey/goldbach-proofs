import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD2Chunk001 : List (ChamberPacket 1) := [
  ⟨⟨⟨![1030, 6170], 2⟩, [⟨![464, 3136], 1⟩, ⟨![566, 3034], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨0, by decide⟩],
    12517616⟩,
  ⟨⟨⟨![1494, 5706], 2⟩, [⟨![566, 3034], 1⟩, ⟨![928, 2672], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨1, by decide⟩],
    2031856⟩,
  ⟨⟨⟨![2032, 5168], 2⟩, [⟨![928, 2672], 1⟩, ⟨![1104, 2496], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨2, by decide⟩],
    983280⟩,
  ⟨⟨⟨![2570, 4630], 2⟩, [⟨![1104, 2496], 1⟩, ⟨![1466, 2134], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨3, by decide⟩],
    458864⟩,
  ⟨⟨⟨![3034, 4166], 2⟩, [⟨![1466, 2134], 1⟩, ⟨![1568, 2032], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨4, by decide⟩],
    196720⟩,
  ⟨⟨⟨![3484, 3716], 2⟩, [⟨![1800, 1800], 1⟩, ⟨![1684, 1916], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨5, by decide⟩],
    196913⟩,
  ⟨⟨⟨![3252, 3948], 2⟩, [⟨![1568, 2032], 1⟩, ⟨![1684, 1916], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD2Chunk001 massD2Chunk001_checked ⟨6, by decide⟩],
    196657⟩]

theorem geometryD2Chunk001_checked :
    geometryD2Chunk001.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
