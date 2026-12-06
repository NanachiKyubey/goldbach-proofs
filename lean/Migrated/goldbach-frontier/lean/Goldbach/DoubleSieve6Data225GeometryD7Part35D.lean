import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk174 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12273, 12725, 12771, 12863, 13779, 14344, 14845], 26⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![965, 965, 965, 965, 1039, 1132, 1169], 2⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 8, 9, 10, 11, 12], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 3, 8, 9, 11, 12], ![0, 7, 3, 4, 8, 9, 12], ![0, 7, 3, 4, 5, 8, 9], ![0, 7, 3, 4, 5, 6, 8], ![0, 1, 7, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 23650⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [0], [7]⟩,
      ⟨⟨![⟨0, 111⟩, ⟨0, 41⟩, ⟨0, 111⟩, ⟨0, 111⟩, ⟨0, 41⟩, ⟨85, 0⟩], ⟨0, 158806⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 37⟩, ⟨5, 0⟩], ⟨0, 82192⟩⟩, [1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26656, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 17554⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 4⟩, ⟨0, 60⟩, ⟨0, 32⟩, ⟨0, 37⟩, ⟨5, 0⟩], ⟨0, 82192⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 46⟩, ⟨0, 102⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 187024⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 46⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 187024⟩⟩, [5], [6]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1], [2, 3, 3, 3, 3, 4], [5, 5, 5, 5, 4], [6, 6, 6, 4], [7, 7, 4], [8, 4], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk105 massD7Chunk105_checked ⟨8, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714218761876297100782140947456563174274205076791243185893250951613564102147888724429891864363008⟩]

theorem geometryD7Chunk174_checked :
    geometryD7Chunk174.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
