import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk181 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10514, 11703, 12010, 12775, 15993, 16205], 22⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![464, 501, 566, 603, 733, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![464, 552, 552, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 6, 9, 8], ![0, 1, 2, 9, 10, 8], ![0, 11, 1, 3, 4, 5], ![0, 12, 1, 2, 3, 5], ![0, 12, 1, 2, 7, 5], ![0, 12, 1, 2, 7, 8], ![0, 12, 1, 2, 10, 8], ![0, 12, 11, 13, 7, 8], ![0, 12, 11, 1, 7, 5], ![0, 12, 11, 1, 7, 8], ![0, 12, 11, 1, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1393⟩, ⟨0, 2244⟩, ⟨0, 161⟩, ⟨0, 1232⟩], ⟨0, 2968136⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [0, 1, 2, 7, 8], [3, 4, 5, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨63418, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨86464, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 28⟩], ⟨0, 13744⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 28⟩], ⟨0, 54576⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨15944, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨0, 74⟩, ⟨28, 0⟩], ⟨4768, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨12316, 0⟩⟩, [7, 8, 9, 10], [14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨0, 4768⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨102, 0⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 45632⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 7, 7, 7, 7, 7, 7], [4, 1, 1, 8, 8, 8, 9], [1, 1, 8, 8, 8, 9], [5, 8, 8, 8, 9], [8, 8, 8, 9], [10, 10, 11], [12, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨19, by decide⟩],
    95361238248333220909111942814529375165160973307784703799146345034872321352372973612302336⟩]

theorem geometryD6Chunk181_checked :
    geometryD6Chunk181.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
