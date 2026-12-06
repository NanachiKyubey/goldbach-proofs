import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk198 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11885, 12313, 12694, 14825, 15253, 19430], 24⟩, [⟨![464, 464, 464, 640, 640, 928], 1⟩, ⟨![464, 464, 464, 668, 668, 872], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![464, 464, 520, 640, 640, 872], 1⟩, ⟨![2384, 2728, 2728, 3136, 3136, 3888], 5⟩, ⟨![464, 520, 520, 640, 640, 816], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![1568, 1568, 1568, 1916, 1916, 2264], 3⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩, ⟨![1568, 1568, 1568, 1744, 1744, 2608], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 5], ![0, 1, 6, 7, 2, 3], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 9, 8], ![0, 1, 6, 8, 3, 5], ![0, 1, 6, 8, 10, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 10, 4, 5], ![0, 1, 8, 10, 11, 4], ![0, 12, 2, 3, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 10, 4, 5], ![0, 13, 8, 10, 11, 4], ![0, 13, 12, 3, 4, 5]], [
      ⟨⟨![⟨0, 102⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 36656⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30160, 0⟩⟩, [0, 1, 10], [5, 6, 7, 8, 9, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 75952⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 15⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 28624⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 36656⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨7, 0⟩, ⟨0, 15⟩, ⟨22, 0⟩, ⟨0, 22⟩], ⟨19952, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 36656⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨7, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨19952, 0⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 19952⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3315, 0⟩, ⟨1071, 0⟩, ⟨0, 1591⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1296880, 0⟩⟩, [5, 7], [6, 8, 9]⟩,
      ⟨⟨![⟨3315, 0⟩, ⟨1071, 0⟩, ⟨0, 1591⟩, ⟨1430, 0⟩, ⟨0, 1430⟩], ⟨1296880, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨65, 0⟩, ⟨65, 0⟩], ⟨143520, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 79⟩, ⟨28, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩], ⟨0, 143520⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨71760, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 4, 4, 1, 1, 5, 5, 5, 2, 3, 3, 3, 3], [6, 7, 8, 8, 5, 5, 5, 2, 3, 3, 3, 3], [9, 8, 8, 5, 5, 5, 2, 3, 3, 3, 3], [8, 8, 5, 5, 5, 2, 3, 3, 3, 3], [10, 5, 5, 5, 2, 3, 3, 3, 3], [5, 5, 5, 2, 3, 3, 3, 3], [10, 10, 2, 3, 3, 3, 3], [11, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [1, 1, 1, 1], [12, 12, 13], [14, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk131 massD6Chunk131_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk131 massD6Chunk131_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk132 massD6Chunk132_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk133 massD6Chunk133_checked ⟨0, by decide⟩],
    95361238248333220909111890158383540886570547396821238738039787286151801848121007619964928⟩]

theorem geometryD6Chunk198_checked :
    geometryD6Chunk198.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
