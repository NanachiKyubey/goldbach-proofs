import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk065 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14089, 14170, 14229, 14722, 14884, 16028, 16278], 29⟩, [⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1524, 1524, 1656, 1656], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![1466, 1466, 1466, 1503, 1503, 1698, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 11, 6], ![0, 7, 8, 9, 10, 5, 6]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨0, 114304⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 93⟩, ⟨0, 14⟩], ⟨0, 114304⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 93⟩, ⟨0, 14⟩], ⟨0, 114304⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 93⟩, ⟨0, 9⟩, ⟨0, 93⟩, ⟨0, 14⟩], ⟨0, 114304⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨98, 0⟩], ⟨284992, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨21, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415906416625573224837126496755766720895632444400558665685199852430729637429394097341041095024065493598208⟩]

theorem geometryD7Chunk065_checked :
    geometryD7Chunk065.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
