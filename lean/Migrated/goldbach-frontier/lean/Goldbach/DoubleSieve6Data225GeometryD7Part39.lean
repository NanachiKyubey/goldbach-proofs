import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk191 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14141, 14516, 14729, 14950, 15583, 16382, 17699], 30⟩, [⟨![1480, 1480, 1480, 1480, 1568, 1568, 1744], 3⟩, ⟨![965, 965, 965, 965, 1002, 1132, 1206], 2⟩, ⟨![928, 965, 965, 1002, 1002, 1132, 1206], 2⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![464, 464, 464, 464, 538, 566, 640], 1⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![2394, 2394, 2394, 2468, 2542, 2830, 2978], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 464, 464, 464, 552, 552, 640], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![486, 486, 486, 508, 530, 530, 574], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 11, 6], ![0, 7, 8, 9, 10, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨21, 0⟩], ⟨77016, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨130, 0⟩, ⟨86, 0⟩], ⟨209096, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨130, 0⟩, ⟨260, 0⟩, ⟨172, 0⟩], ⟨418192, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨144, 0⟩, ⟨260, 0⟩, ⟨186, 0⟩], ⟨453136, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 144⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 144⟩, ⟨0, 181⟩, ⟨0, 107⟩], ⟨0, 292608⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk123 massD7Chunk123_checked ⟨9, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686438695384124759154305839029764996293769365848100771366628658098517730670756472090001408⟩]

theorem geometryD7Chunk191_checked :
    geometryD7Chunk191.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
