import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk186 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9316, 10186, 10456, 10994, 13641, 13807], 19⟩, [⟨![464, 552, 552, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 552, 552, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 8, 9, 10], ![0, 1, 2, 6, 8, 10], ![0, 1, 2, 6, 4, 10], ![0, 1, 2, 9, 4, 10], ![0, 1, 2, 9, 3, 4], ![0, 11, 1, 8, 9, 10], ![0, 11, 12, 3, 4, 5], ![0, 11, 1, 9, 4, 10], ![0, 11, 1, 9, 3, 4], ![0, 11, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 7⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨4672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨46142, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 15648⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨16, 0⟩, ⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 14⟩], ⟨0, 20232⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 58⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 57118⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1670⟩⟩, [3, 8], [6, 7, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 7⟩, ⟨0, 14⟩], ⟨0, 68808⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 4672⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 59744⟩⟩, [6, 10], [7, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨31296, 0⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 81696⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 6, 6, 2, 3, 3, 3, 3], [7, 8, 8, 2, 3, 3, 3, 3], [8, 8, 2, 3, 3, 3, 3], [9, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [6, 6, 6, 6], [10, 10, 10], [9, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk109 massD6Chunk109_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk109 massD6Chunk109_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk110 massD6Chunk110_checked ⟨10, by decide⟩],
    95361238248333220909105202827862587505212306554012948891477935748766686209252697726517248⟩]

theorem geometryD6Chunk186_checked :
    geometryD6Chunk186.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
