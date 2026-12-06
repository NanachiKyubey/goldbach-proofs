import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk188 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12191, 12645, 13054, 14027, 17121, 17362], 24⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![1568, 1568, 1568, 1744, 2176, 2176], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 11, 3, 8, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 4, 5], ![0, 12, 2, 6, 7, 5], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 72⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 72⟩, ⟨0, 65⟩], ⟨0, 160608⟩⟩, [0, 9], [1, 2, 10, 11]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨123718, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 60⟩, ⟨0, 23⟩], ⟨0, 71272⟩⟩, [0, 1, 2], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4166, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨30424, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 0⟩], ⟨0, 87216⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5270⟩⟩, [3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 111⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 199⟩, ⟨0, 46⟩], ⟨0, 229760⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 120⟩, ⟨0, 46⟩], ⟨0, 142544⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 97⟩, ⟨0, 0⟩], ⟨0, 59744⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34970⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩], ⟨152880, 0⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 6, 6, 3, 4, 4, 4, 4], [7, 8, 8, 3, 4, 4, 4, 4], [8, 8, 3, 4, 4, 4, 4], [9, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [10, 10, 10, 10], [0, 0, 11], [5, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk113 massD6Chunk113_checked ⟨18, by decide⟩],
    95361238248333220909105202827862587505215228843663764344334561006928536351551494897532928⟩]

theorem geometryD6Chunk188_checked :
    geometryD6Chunk188.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
