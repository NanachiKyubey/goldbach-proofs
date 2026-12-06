import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk193 : List (ChamberPacket 6) := [
  ⟨⟨⟨![13117, 13610, 13823, 13948, 14485, 15228, 16589], 28⟩, [⟨![464, 508, 508, 508, 508, 508, 596], 1⟩, ⟨![1392, 1466, 1466, 1466, 1466, 1698, 1846], 3⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![965, 965, 965, 965, 1002, 1132, 1206], 2⟩, ⟨![464, 464, 464, 464, 538, 566, 640], 1⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![928, 965, 965, 1002, 1002, 1132, 1206], 2⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1568, 1744], 3⟩, ⟨![464, 464, 464, 464, 552, 552, 640], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨46476, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨116, 0⟩, ⟨65, 0⟩, ⟨0, 65⟩, ⟨116, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨185904, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨65, 0⟩, ⟨0, 65⟩, ⟨116, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨125584, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨79, 0⟩, ⟨0, 51⟩, ⟨130, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 130⟩, ⟨130, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨0, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk126 massD7Chunk126_checked ⟨7, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686438816800930523262264931709465570204522362938180133602654187759103177062349882974535680⟩]

theorem geometryD7Chunk193_checked :
    geometryD7Chunk193.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
