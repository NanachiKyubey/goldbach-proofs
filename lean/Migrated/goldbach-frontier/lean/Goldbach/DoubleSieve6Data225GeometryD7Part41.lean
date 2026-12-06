import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk201 : List (ChamberPacket 6) := [
  ⟨⟨⟨![18559, 18684, 18897, 19911, 20073, 20918, 23358], 39⟩, [⟨![3424, 3424, 3424, 3600, 3600, 3600, 4128], 7⟩, ⟨![2394, 2394, 2394, 2468, 2468, 2830, 3052], 5⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![464, 464, 464, 501, 501, 566, 640], 1⟩, ⟨![464, 464, 464, 464, 538, 566, 640], 1⟩, ⟨![928, 965, 965, 1002, 1002, 1132, 1206], 2⟩, ⟨![1429, 1429, 1429, 1503, 1503, 1698, 1809], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![1392, 1392, 1392, 1568, 1568, 1568, 1920], 3⟩, ⟨![464, 464, 464, 464, 552, 552, 640], 1⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![4352, 4352, 4352, 4704, 4704, 4704, 5232], 9⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 6, 11], ![0, 7, 8, 9, 10, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨181, 0⟩, ⟨181, 0⟩, ⟨93, 0⟩], ⟨234000, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 65⟩, ⟨181, 0⟩, ⟨181, 0⟩, ⟨93, 0⟩], ⟨234000, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨130, 0⟩, ⟨0, 0⟩, ⟨181, 0⟩, ⟨246, 0⟩, ⟨158, 0⟩], ⟨396240, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨130, 0⟩, ⟨0, 0⟩, ⟨195, 0⟩, ⟨232, 0⟩, ⟨158, 0⟩], ⟨396240, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 195⟩, ⟨0, 232⟩, ⟨0, 158⟩], ⟨0, 396240⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk133 massD7Chunk133_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk134 massD7Chunk134_checked ⟨0, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686936018620534545796460352451505551537079564175169728803002491190873835637601157399969792⟩]

theorem geometryD7Chunk201_checked :
    geometryD7Chunk201.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
