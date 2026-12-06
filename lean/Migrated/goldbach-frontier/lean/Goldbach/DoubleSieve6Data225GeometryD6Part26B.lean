import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk130 : List (ChamberPacket 5) := [
  ⟨⟨⟨![13234, 13447, 13984, 14662, 15986, 25887], 27⟩, [⟨![1466, 1466, 1466, 1698, 1846, 2858], 3⟩, ⟨![508, 508, 508, 508, 596, 972], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![1480, 1480, 1568, 1568, 1744, 2960], 3⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![965, 965, 1002, 1132, 1206, 1930], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 7, 2, 3, 4, 5], ![0, 7, 8, 3, 4, 5], ![0, 7, 8, 9, 4, 5], ![0, 7, 8, 9, 10, 5], ![0, 11, 6, 2, 4, 5], ![0, 11, 7, 9, 4, 5], ![0, 11, 7, 9, 10, 5], ![0, 11, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3136⟩⟩, [0, 2, 3, 4, 5], [1, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨116, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [0, 1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 116⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 116⟩], ⟨0, 181888⟩⟩, [0, 1], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨14, 0⟩, ⟨88, 0⟩, ⟨0, 65⟩], ⟨0, 21952⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 0⟩, ⟨88, 0⟩, ⟨0, 79⟩], ⟨0, 37408⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨144, 0⟩, ⟨93, 0⟩, ⟨167, 0⟩, ⟨14, 0⟩], ⟨225792, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨167, 0⟩, ⟨0, 0⟩], ⟨210336, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 93⟩, ⟨0, 167⟩, ⟨0, 14⟩], ⟨0, 225792⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 3, 0, 0, 0, 0], [4, 4, 0, 0, 0, 0], [5, 0, 0, 0, 0], [0, 0, 0, 0], [6, 6, 6], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk062 massD6Chunk062_checked ⟨0, by decide⟩],
    95361242991169959064005978508918457707735334832488588593844416695623044732038659887333376⟩]

theorem geometryD6Chunk130_checked :
    geometryD6Chunk130.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
