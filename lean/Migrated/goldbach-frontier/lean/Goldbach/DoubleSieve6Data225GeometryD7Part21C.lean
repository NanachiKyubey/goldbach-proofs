import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk103 : List (ChamberPacket 6) := [
  ⟨⟨⟨![4218, 4232, 4260, 4842, 4870, 4898, 5080], 9⟩, [⟨![1420, 1420, 1420, 1614, 1614, 1614, 1698], 3⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨9, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254013030766740932503381350638453192945140203655947031710118889314180991099415651470658240512⟩]

theorem geometryD7Chunk103_checked :
    geometryD7Chunk103.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
