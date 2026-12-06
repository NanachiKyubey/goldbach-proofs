import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk025 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11794, 12461, 12514, 12620, 13390, 13443, 13778], 25⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 8, 9, 2, 3], ![0, 1, 7, 8, 9, 10, 3], ![0, 1, 7, 8, 2, 3, 4], ![0, 1, 7, 2, 3, 4, 6], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨22, 0⟩, ⟨29, 0⟩, ⟨15, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨66748, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩], ⟨32752, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨51, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨88, 0⟩], ⟨98256, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 116⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 230336⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 116⟩, ⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 230336⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 3, 4, 1], [3, 4, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨1, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525093951914292009274240471993000746037855586440943474558224915492328705741624681486068463173632⟩]

theorem geometryD7Chunk025_checked :
    geometryD7Chunk025.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
