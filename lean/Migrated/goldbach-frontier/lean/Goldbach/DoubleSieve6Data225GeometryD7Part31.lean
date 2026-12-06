import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk151 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7256, 7293, 7330, 7552, 7626, 8416, 8527], 15⟩, [⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![1466, 1466, 1466, 1503, 1503, 1698, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![965, 965, 965, 1002, 1002, 1132, 1169], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk077 massD7Chunk077_checked ⟨12, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170045339399670898734607700788906219724196090085916359415288485876947853833217339874434878503034864795648⟩]

theorem geometryD7Chunk151_checked :
    geometryD7Chunk151.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
