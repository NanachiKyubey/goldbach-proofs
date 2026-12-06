import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk116 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10147, 10582, 11054, 11430, 12061, 20326], 21⟩, [⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 2, 6, 5], ![0, 1, 8, 10, 6, 5], ![0, 1, 8, 10, 9, 5], ![0, 11, 12, 3, 7, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 3, 7, 4], ![0, 12, 1, 3, 7, 4]], [
      ⟨⟨![⟨126, 0⟩, ⟨0, 196⟩, ⟨0, 70⟩, ⟨0, 529⟩, ⟨378, 0⟩], ⟨0, 146282⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨196, 0⟩, ⟨322, 0⟩, ⟨529, 0⟩, ⟨0, 126⟩], ⟨424490, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 14⟩, ⟨0, 5⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 12934⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨711, 0⟩, ⟨0, 1106⟩, ⟨0, 395⟩, ⟨0, 1439⟩, ⟨378, 0⟩], ⟨0, 986992⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨14, 0⟩, ⟨5, 0⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨27046, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 27046⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨9018, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨3866, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1817, 0⟩, ⟨0, 0⟩, ⟨0, 395⟩, ⟨0, 1439⟩, ⟨1484, 0⟩], ⟨747216, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨5152, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 14⟩], ⟨0, 56922⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 4058⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5], [1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5], [6, 7, 8, 8, 8, 4, 4, 4, 4, 5], [7, 8, 8, 8, 4, 4, 4, 4, 5], [8, 8, 8, 4, 4, 4, 4, 5], [9, 9, 4, 4, 4, 4, 5], [10, 4, 4, 4, 4, 5], [4, 4, 4, 4, 5], [11, 11, 11, 12], [13, 14, 12], [14, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨26, by decide⟩],
    95361242991169959064005978508893349327732186288716448024481904866580441566579682363572224⟩]

theorem geometryD6Chunk116_checked :
    geometryD6Chunk116.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
