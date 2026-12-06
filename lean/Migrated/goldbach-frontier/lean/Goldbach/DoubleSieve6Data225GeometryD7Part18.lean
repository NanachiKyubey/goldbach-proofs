import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk086 : List (ChamberPacket 6) := [
  ⟨⟨⟨![16502, 16531, 16888, 17271, 17643, 18369, 19196], 34⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1058, 1076, 1132], 2⟩, ⟨![492, 492, 501, 501, 510, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 4, 5, 6], ![0, 1, 7, 8, 2, 5, 6], ![0, 1, 7, 8, 9, 2, 6], ![0, 1, 7, 8, 9, 10, 2], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨42, 0⟩, ⟨23, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨85344, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨60, 0⟩, ⟨56, 0⟩, ⟨37, 0⟩, ⟨79, 0⟩, ⟨42, 0⟩], ⟨177696, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 9⟩, ⟨0, 46⟩], ⟨0, 89296⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 9⟩, ⟨0, 46⟩], ⟨0, 89296⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨11, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254004584042397535033380991161059235258639067251790640042096947391448005153767264471559962624⟩]

theorem geometryD7Chunk086_checked :
    geometryD7Chunk086.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
