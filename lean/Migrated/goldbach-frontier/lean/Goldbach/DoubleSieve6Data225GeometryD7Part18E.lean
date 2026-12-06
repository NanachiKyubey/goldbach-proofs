import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk090 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8791, 8806, 8811, 9245, 9265, 9704, 10178], 18⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨7, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254012541214180091619655477275384079834759468508048428423018644310095559840085885142219882496⟩]

theorem geometryD7Chunk090_checked :
    geometryD7Chunk090.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
