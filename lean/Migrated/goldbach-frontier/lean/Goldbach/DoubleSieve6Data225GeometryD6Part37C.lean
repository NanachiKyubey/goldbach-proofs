import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk183 : List (ChamberPacket 5) := [
  ⟨⟨⟨![13241, 13866, 14516, 16104, 19505, 19968], 27⟩, [⟨![464, 464, 464, 640, 784, 784], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![464, 464, 566, 640, 696, 770], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![464, 501, 566, 603, 733, 733], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![464, 464, 566, 640, 733, 733], 1⟩, ⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![1568, 1568, 1568, 1744, 2176, 2176], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 7, 3, 4, 5], ![0, 1, 7, 3, 6, 5], ![0, 1, 7, 8, 6, 5], ![0, 1, 7, 8, 9, 5], ![0, 1, 7, 10, 4, 5], ![0, 1, 7, 10, 9, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 12, 2, 4, 5], ![0, 13, 12, 2, 4, 5], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 10, 4, 5], ![0, 13, 1, 10, 9, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1568⟩⟩, [0, 2, 8], [1, 3, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 51⟩], ⟨0, 124432⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨116704, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5168, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 65264⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨14704, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨36656, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1568, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 0⟩], ⟨0, 87216⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30160, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 65⟩], ⟨0, 152880⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 72⟩, ⟨0, 65⟩], ⟨0, 160608⟩⟩, [12], [13, 14]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3], [7, 7, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 3, 9, 9, 9, 9], [3, 9, 9, 9, 9], [9, 9, 9, 9], [10, 10, 10], [11, 11], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk102 massD6Chunk102_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk103 massD6Chunk103_checked ⟨8, by decide⟩],
    95361238248333220909111942814529375165163895597435519252002970293034171494671770783318016⟩]

theorem geometryD6Chunk183_checked :
    geometryD6Chunk183.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
