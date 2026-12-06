import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk095 : List (ChamberPacket 6) := [
  ⟨⟨⟨![9770, 9780, 9785, 9795, 10775, 10785, 11310], 20⟩, [⟨![979, 979, 979, 979, 1076, 1076, 1132], 2⟩, ⟨![1466, 1466, 1466, 1466, 1619, 1619, 1698], 3⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![487, 487, 492, 492, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1476, 1614, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨27, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940251967548066063048947112545472656284653605205588393097769961752117264137162780451297216692224⟩]

theorem geometryD7Chunk095_checked :
    geometryD7Chunk095.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
