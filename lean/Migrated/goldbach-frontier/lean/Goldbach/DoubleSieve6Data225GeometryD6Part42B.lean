import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk210 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6540, 6596, 6764, 7126, 7794, 8380], 12⟩, [⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 4, 7], ![0, 1, 3, 4, 8, 7], ![0, 9, 10, 2, 6, 5], ![0, 9, 1, 2, 6, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 3, 4, 7], ![0, 11, 10, 2, 6, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 130⟩, ⟨0, 102⟩], ⟨0, 199448⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨116, 0⟩, ⟨130, 0⟩, ⟨102, 0⟩], ⟨265104, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨58, 0⟩, ⟨58, 0⟩, ⟨65, 0⟩, ⟨51, 0⟩], ⟨168432, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 99724⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [0, 1, 2, 3], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2904, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨0, 48380⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 51344⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨117000, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 51344⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4], [5, 6, 6, 6, 6], [6, 6, 6, 6], [7, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨34, by decide⟩],
    95361238248333220905438597424984266214547166591040589487542242972604254502131887457173504⟩]

theorem geometryD6Chunk210_checked :
    geometryD6Chunk210.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
