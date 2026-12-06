import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk101 : List (ChamberPacket 6) := [
  ⟨⟨⟨![3262, 3304, 3332, 3738, 3794, 3822, 3948], 7⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨17, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254012533443504522716739195282533119041439399874275741283319056929927871790055916750860451840⟩]

theorem geometryD7Chunk101_checked :
    geometryD7Chunk101.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
