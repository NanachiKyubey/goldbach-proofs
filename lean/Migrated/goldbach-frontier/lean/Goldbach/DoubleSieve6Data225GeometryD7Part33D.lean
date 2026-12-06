import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part11

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk164 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10288, 10804, 10850, 10942, 11618, 12154, 12544], 22⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 8, 9, 2, 3], ![0, 1, 7, 8, 9, 10, 3], ![0, 1, 7, 8, 2, 3, 4], ![0, 1, 7, 2, 3, 4, 6], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 92352⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨23650, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 168736⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨111840, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨111840, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 3, 4, 1], [3, 4, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk086 massD7Chunk086_checked ⟨17, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578231725955387018387119241287011059671506684416753879501642777179452977603982649363418511835136⟩]

theorem geometryD7Chunk164_checked :
    geometryD7Chunk164.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
