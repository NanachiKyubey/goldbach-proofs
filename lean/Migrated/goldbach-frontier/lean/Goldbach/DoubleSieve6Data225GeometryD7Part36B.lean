import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk177 : List (ChamberPacket 6) := [
  ⟨⟨⟨![16151, 16644, 16857, 16982, 17357, 18480, 19929], 34⟩, [⟨![1392, 1466, 1466, 1466, 1466, 1698, 1846], 3⟩, ⟨![464, 508, 508, 508, 508, 508, 596], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1568, 1744], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![2496, 2496, 2496, 2496, 2496, 2672, 2848], 5⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![965, 965, 965, 965, 1002, 1132, 1206], 2⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![1466, 1466, 1466, 1466, 1466, 1698, 1772], 3⟩, ⟨![1392, 1466, 1466, 1466, 1540, 1698, 1772], 3⟩, ⟨![928, 965, 965, 1002, 1002, 1132, 1206], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨79, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩], ⟨143360, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨209, 0⟩, ⟨79, 0⟩, ⟨246, 0⟩], ⟨407520, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨158, 0⟩, ⟨28, 0⟩, ⟨209, 0⟩, ⟨79, 0⟩, ⟨246, 0⟩], ⟨407520, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨79, 0⟩, ⟨0, 51⟩, ⟨130, 0⟩, ⟨79, 0⟩, ⟨167, 0⟩], ⟨210336, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨24904, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨9, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686438816800930523262264931709465766363951593771954003471073662998678680260957522475614208⟩]

theorem geometryD7Chunk177_checked :
    geometryD7Chunk177.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD7Chunk178 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7182, 7256, 7293, 7367, 7959, 8416, 8527], 15⟩, [⟨![965, 965, 965, 965, 1076, 1132, 1132], 2⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![965, 965, 965, 965, 1039, 1132, 1169], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk108 massD7Chunk108_checked ⟨10, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124712132837036530587029802059071631971043565474891515947936435333216632882113033423087224099962880⟩]

theorem geometryD7Chunk178_checked :
    geometryD7Chunk178.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
