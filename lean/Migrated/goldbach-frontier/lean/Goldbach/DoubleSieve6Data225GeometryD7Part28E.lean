import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk140 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7002, 7464, 7473, 7491, 8028, 8034, 8508], 15⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨23, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714218761876297100782140947456563174274205076791243185893261585437530381474871954886374107119616⟩]

theorem geometryD7Chunk140_checked :
    geometryD7Chunk140.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
