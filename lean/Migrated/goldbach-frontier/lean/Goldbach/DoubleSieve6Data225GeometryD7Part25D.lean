import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk125 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8418, 8958, 8976, 9018, 9591, 9633, 10206], 18⟩, [⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 8, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2496⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨37, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578362605516866509118161988922491336406911905351015615012990674797365972916590086567163120844800⟩]

theorem geometryD7Chunk125_checked :
    geometryD7Chunk125.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
