import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk045 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11424, 11869, 11922, 12028, 12855, 13002, 13300], 24⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 3, 5, 6], ![0, 1, 7, 8, 2, 3, 6], ![0, 1, 7, 8, 9, 2, 3], ![0, 1, 7, 8, 9, 10, 2], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨44, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨44, 0⟩], ⟨176168, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩], ⟨32752, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨44, 0⟩], ⟨176168, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨79, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨155152, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨79, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨155152, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨11, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804134052057905814353979742458447413986148990686665246055435194599596014397572096340931383394304⟩]

theorem geometryD7Chunk045_checked :
    geometryD7Chunk045.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
