import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk072Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13162, 13578, 13786, 14400, 17078, 21596], 26⟩, [⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 8, 5], ![0, 1, 3, 6, 9, 8], ![0, 1, 3, 6, 8, 5], ![0, 10, 3, 4, 8, 5], ![0, 10, 3, 6, 9, 8], ![0, 10, 3, 6, 8, 5], ![0, 10, 11, 4, 8, 5], ![0, 10, 11, 12, 8, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 15, 9, 8], ![0, 10, 14, 15, 12, 8], ![0, 10, 14, 6, 9, 8], ![0, 10, 14, 6, 8, 5], ![0, 10, 14, 12, 8, 5], ![0, 10, 14, 12, 13, 5], ![0, 16, 17, 1, 9, 8], ![0, 16, 17, 15, 9, 8], ![0, 16, 17, 15, 12, 8], ![0, 16, 1, 7, 6, 5], ![0, 16, 1, 6, 9, 8], ![0, 16, 1, 6, 8, 5], ![0, 16, 14, 15, 9, 8], ![0, 16, 14, 15, 12, 8], ![0, 16, 14, 6, 9, 8], ![0, 16, 14, 6, 8, 5], ![0, 16, 14, 12, 8, 5], ![0, 16, 14, 12, 13, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨0, 92⟩, ⟨0, 23⟩], ⟨24456, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 111⟩, ⟨0, 27⟩, ⟨0, 23⟩, ⟨0, 92⟩, ⟨0, 23⟩], ⟨0, 149592⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 84⟩, ⟨0, 88⟩, ⟨92, 0⟩, ⟨23, 0⟩], ⟨0, 24456⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [6, 9, 10, 11], [7, 8, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 42⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [7, 12, 13, 14, 24, 25, 26], [8, 15, 16, 17, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 200⟩, ⟨0, 28⟩], ⟨0, 289936⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 28⟩], ⟨0, 176736⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 25⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 12144⟩⟩, [12, 19, 24], [13, 20, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [12, 13, 18, 19, 20, 24, 25], [14, 15, 21, 22, 23, 26, 27]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 93⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [14, 15, 26, 27], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 259⟩, ⟨0, 651⟩, ⟨651, 0⟩, ⟨2046, 0⟩, ⟨0, 259⟩], ⟨872100, 0⟩⟩, [16, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 12144⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨93, 0⟩, ⟨0, 148⟩, ⟨0, 37⟩], ⟨0, 124616⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨148, 0⟩, ⟨37, 0⟩], ⟨124616, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 4, 4, 4, 4, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 14, 14, 14, 18, 18, 18, 18, 18, 18], [13, 14, 14, 14, 18, 18, 18, 18, 18, 18], [14, 14, 14, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 20, 20, 20, 20], [21, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20], [13, 14, 14, 10, 10], [14, 14, 10, 10], [10, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk029 massD6Chunk029_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk030 massD6Chunk030_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨1, by decide⟩],
    95361242991177196069583310667861540117504608540047714331323760575531498304220494206861312⟩

end Goldbach.DS6.Finite
