import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk115 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7442, 7977, 7986, 8004, 8554, 8563, 9074], 16⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨3, by decide⟩],
    2826771855454557901022351665976301984820029451586679973569642818775574910299191625811773213307379970821564391723213280171032108004443131896151948275018464965037834371072⟩]

theorem geometryD7Chunk115_checked :
    geometryD7Chunk115.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
