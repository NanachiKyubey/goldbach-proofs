import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk010 : List (ChamberPacket 6) := [
  ⟨⟨⟨![16109, 16331, 17585, 17719, 17786, 18142, 18728], 34⟩, [⟨![1392, 1392, 1568, 1568, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![1480, 1480, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![1415, 1415, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![2366, 2366, 2598, 2598, 2598, 2644, 2830], 5⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 7, 8], ![0, 1, 2, 3, 5, 6, 8], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 10, 9, 4, 5, 6], ![0, 11, 1, 2, 3, 7, 8]], [
      ⟨⟨![⟨42, 0⟩, ⟨0, 88⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨46, 0⟩], ⟨82800, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨46, 0⟩], ⟨82800, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 44⟩, ⟨0, 23⟩], ⟨0, 100568⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨44, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨0, 31512⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2, 3], [4, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD7Chunk002 massD7Chunk002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk002 massD7Chunk002_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk002 massD7Chunk002_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk002 massD7Chunk002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk003 massD7Chunk003_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk003 massD7Chunk003_checked ⟨1, by decide⟩],
    2826771855454566280902307880099489218585653330240509017741181546709766369634067399208447178771445177181401475104740797344150600126246310067026074277339026660221790453760⟩]

theorem geometryD7Chunk010_checked :
    geometryD7Chunk010.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
