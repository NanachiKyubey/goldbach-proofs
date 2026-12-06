import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk071 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8105, 8313, 8521, 8884, 11499, 12278], 16⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 9], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 10, 11, 7, 4, 5], ![0, 10, 1, 7, 4, 5], ![0, 10, 1, 8, 4, 9], ![0, 10, 1, 8, 7, 4]], [
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨158224, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 116⟩, ⟨0, 28⟩], ⟨0, 158224⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 86464⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨28448, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨36656, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 13744⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 7], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨0, by decide⟩],
    95361242991177196069583310667861540117504608539873489760109277189555103958781740923748352⟩]

theorem geometryD6Chunk071_checked :
    geometryD6Chunk071.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
