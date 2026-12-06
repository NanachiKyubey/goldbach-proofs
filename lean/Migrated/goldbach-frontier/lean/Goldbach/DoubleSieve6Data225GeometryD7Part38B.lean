import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk187 : List (ChamberPacket 6) := [
  ⟨⟨⟨![15658, 15908, 16246, 16342, 17225, 18052, 19369], 33⟩, [⟨![1480, 1480, 1480, 1480, 1568, 1568, 1744], 3⟩, ⟨![965, 965, 965, 965, 1002, 1132, 1206], 2⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![464, 464, 464, 464, 538, 566, 640], 1⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![1429, 1429, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![2394, 2394, 2394, 2468, 2542, 2830, 2978], 5⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 464, 464, 464, 552, 552, 640], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![486, 486, 486, 508, 530, 530, 574], 1⟩, ⟨![2408, 2408, 2496, 2496, 2672, 2672, 2848], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 5, 10, 6], ![0, 7, 8, 9, 5, 11, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨21, 0⟩], ⟨77016, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨130, 0⟩, ⟨195, 0⟩, ⟨107, 0⟩], ⟨286112, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨14, 0⟩, ⟨144, 0⟩, ⟨195, 0⟩, ⟨121, 0⟩], ⟨321056, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨158, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨144, 0⟩, ⟨195, 0⟩, ⟨121, 0⟩], ⟨321056, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨158, 0⟩, ⟨0, 0⟩, ⟨158, 0⟩, ⟨0, 0⟩, ⟨195, 0⟩, ⟨121, 0⟩], ⟨321056, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk116 massD7Chunk116_checked ⟨14, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351678481523601568172879819724704920420173368109590312390444931739450963044352135801430081536⟩]

theorem geometryD7Chunk187_checked :
    geometryD7Chunk187.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
