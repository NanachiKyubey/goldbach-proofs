import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk089 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7098, 7380, 7756, 7868, 9764, 10534], 14⟩, [⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 6, 5, 9], ![0, 1, 8, 2, 6, 5], ![0, 1, 8, 2, 5, 7], ![0, 10, 11, 2, 3, 6], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 4, 5, 7], ![0, 12, 8, 6, 5, 9], ![0, 12, 8, 2, 6, 5], ![0, 12, 8, 2, 5, 7], ![0, 12, 13, 8, 2, 7], ![0, 12, 13, 10, 2, 7], ![0, 12, 13, 10, 11, 2], ![0, 12, 10, 2, 6, 5], ![0, 12, 10, 2, 5, 7], ![0, 12, 10, 11, 2, 6]], [
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨4724, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2, 6, 7, 8, 9], [3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12], [6, 7, 8, 9, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 88552⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨79, 0⟩, ⟨28, 0⟩], ⟨81312, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 5⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 81312⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨25052, 0⟩⟩, [7, 8, 16], [9, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 102⟩, ⟨0, 37⟩], ⟨0, 138360⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 88552⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 88552⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 93⟩, ⟨0, 28⟩], ⟨0, 100208⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 81312⟩⟩, [16, 17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2], [8, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2], [9, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2], [10, 10, 11, 11, 11, 3, 3, 3], [12, 11, 11, 11, 3, 3, 3], [11, 11, 11, 3, 3, 3], [13, 13, 14, 14, 14], [15, 14, 14, 14], [14, 14, 14], [9, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨35, by decide⟩],
    95361242991177196069576570668339248103484019581766038113711567083271844865399122355552256⟩]

theorem geometryD6Chunk089_checked :
    geometryD6Chunk089.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
