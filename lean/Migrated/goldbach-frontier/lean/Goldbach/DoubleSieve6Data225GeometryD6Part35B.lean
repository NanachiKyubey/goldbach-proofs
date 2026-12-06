import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part11

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk172 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10147, 11054, 11430, 12061, 15385, 15523], 21⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![464, 501, 566, 603, 733, 733], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 538, 538, 566, 747, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 2, 7, 8, 4], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 10, 9], ![0, 1, 3, 6, 5, 9], ![0, 11, 1, 2, 7, 8], ![0, 12, 1, 4, 5, 9], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 2, 8, 4], ![0, 12, 11, 1, 2, 8]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 19⟩, ⟨0, 28⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 86096⟩⟩, [0, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨28, 0⟩], ⟨122160, 0⟩⟩, [0, 1, 9], [2, 3, 10]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 91248⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨55494, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨19, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 585⟩, ⟨1879, 0⟩, ⟨2671, 0⟩, ⟨0, 0⟩, ⟨2464, 0⟩], ⟨3966192, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨55184, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2134⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨91248, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩], ⟨85370, 0⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 4, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4], [0, 0, 3, 4, 4, 4, 4], [6, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [7, 7, 7, 7], [8, 8, 9], [1, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk087 massD6Chunk087_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk087 massD6Chunk087_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk087 massD6Chunk087_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk088 massD6Chunk088_checked ⟨8, by decide⟩],
    95361238248333220909111946105538489807573057617723068913847355000344052619532700309520384⟩]

theorem geometryD6Chunk172_checked :
    geometryD6Chunk172.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
