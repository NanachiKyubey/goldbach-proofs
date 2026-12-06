import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk082 : List (ChamberPacket 6) := [
  ⟨⟨⟨![3276, 3507, 3535, 3549, 3577, 3808, 3948], 7⟩, [⟨![464, 508, 508, 508, 508, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨9, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266976620425514502362057266815949177710277847015832116177080235728631601380402412079751888896⟩]

theorem geometryD7Chunk082_checked :
    geometryD7Chunk082.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
