import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk031 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17694, 17738, 17936, 18420, 18684, 19432, 19696], 36⟩, [⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![2496, 2496, 2496, 2584, 2584, 2672, 2672], 5⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![1480, 1480, 1480, 1524, 1524, 1656, 1656], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 9, 2, 4, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1016⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2032, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3048, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk012 massD7Chunk012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk012 massD7Chunk012_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk012 massD7Chunk012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk012 massD7Chunk012_checked ⟨20, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415906416625573224837126496755766720895632444400558665685199852430740271253360376668024325480547736354816⟩]

theorem geometryD7Chunk031_checked :
    geometryD7Chunk031.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
