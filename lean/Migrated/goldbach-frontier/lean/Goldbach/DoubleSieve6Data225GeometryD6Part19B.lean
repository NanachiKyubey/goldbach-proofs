import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk095 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8638, 9272, 9384, 9552, 10846, 13508], 17⟩, [⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 11, 3, 5], ![0, 9, 10, 11, 12, 3], ![0, 13, 9, 3, 4, 5], ![0, 13, 9, 11, 3, 5], ![0, 13, 9, 11, 12, 3], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 9, 3, 4], ![0, 13, 14, 9, 12, 3], ![0, 13, 14, 15, 6, 3], ![0, 13, 14, 15, 12, 3], ![0, 13, 14, 15, 6, 7], ![0, 13, 14, 15, 16, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6680⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨58, 0⟩, ⟨95, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨157544, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 29872⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6680⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4416⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨406, 0⟩, ⟨406, 0⟩, ⟨665, 0⟩, ⟨2811, 0⟩, ⟨259, 0⟩], ⟨2547240, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 65⟩, ⟨0, 7⟩], ⟨0, 76632⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨0, 4968⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [6, 9, 14, 15, 16], [7, 10, 17, 18, 19]⟩,
      ⟨⟨![⟨455, 0⟩, ⟨0, 616⟩, ⟨616, 0⟩, ⟨1950, 0⟩, ⟨161, 0⟩], ⟨1439616, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨88, 0⟩, ⟨0, 88⟩, ⟨130, 0⟩, ⟨0, 23⟩], ⟨25592, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 130⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨111, 0⟩, ⟨0, 111⟩, ⟨130, 0⟩, ⟨0, 23⟩], ⟨25592, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 34352⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨111, 0⟩, ⟨0, 111⟩, ⟨222, 0⟩, ⟨0, 23⟩], ⟨77664, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨111, 0⟩, ⟨0, 111⟩, ⟨0, 130⟩, ⟨0, 88⟩], ⟨0, 193328⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨130, 0⟩, ⟨88, 0⟩], ⟨193328, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 88⟩], ⟨0, 131504⟩⟩, [14, 15], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 7924⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 130⟩, ⟨0, 144⟩], ⟨0, 225024⟩⟩, [16, 17], [20, 21]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩], ⟨77246, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 44⟩], ⟨0, 65752⟩⟩, [20], [21]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [8, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 8, 8, 17, 17], [16, 16, 8, 8, 17, 17], [8, 18, 18, 19, 19], [18, 18, 19, 19], [20, 21, 21], [21, 21], [22], []],
    [VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk047 massD6Chunk047_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨13, by decide⟩],
    95361242991177196069576567377330133461071935272001897570225040503776507943678148941447168⟩]

theorem geometryD6Chunk095_checked :
    geometryD6Chunk095.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
