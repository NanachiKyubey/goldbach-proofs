import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk055 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14402, 14776, 14829, 14935, 16132, 16226, 16700], 30⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 4, 5, 6], ![0, 1, 7, 8, 2, 5, 6], ![0, 1, 7, 8, 9, 2, 5], ![0, 1, 7, 8, 9, 10, 2], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩], ⟨277152, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26656, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨121, 0⟩, ⟨65, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩], ⟨277152, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨42, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨9, 0⟩, ⟨93, 0⟩], ⟨79968, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨42, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨20, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940121087978815896749001448627999528588847383061154552447043369033707138941478171407404735922176⟩]

theorem geometryD7Chunk055_checked :
    geometryD7Chunk055.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
