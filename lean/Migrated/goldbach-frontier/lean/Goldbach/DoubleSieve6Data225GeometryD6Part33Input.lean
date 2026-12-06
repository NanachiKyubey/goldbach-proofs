import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk161Packet : ChamberPacket 5 :=
  ⟨⟨⟨![18051, 18654, 18806, 20680, 26403, 27006], 36⟩, [⟨![1568, 1568, 1568, 1744, 2176, 2176], 3⟩, ⟨![464, 464, 464, 640, 784, 784], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 7], ![0, 10, 8, 2, 4, 5], ![0, 10, 8, 2, 5, 7], ![0, 10, 8, 9, 2, 7], ![0, 10, 11, 2, 4, 5], ![0, 10, 11, 2, 5, 7], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 13, 14, 7], ![0, 10, 11, 13, 5, 7], ![0, 10, 15, 11, 2, 7], ![0, 10, 15, 11, 14, 7], ![0, 10, 15, 9, 2, 7], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 6, 5, 7], ![0, 11, 16, 13, 14, 7], ![0, 11, 16, 13, 5, 7], ![0, 11, 16, 6, 5, 7], ![0, 11, 17, 12, 4, 5], ![0, 11, 17, 12, 13, 5], ![0, 11, 17, 3, 4, 5], ![0, 11, 17, 3, 6, 5], ![0, 11, 17, 16, 13, 5], ![0, 11, 17, 16, 6, 5]], [
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 18, 26], [1, 19, 27]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨74, 0⟩], ⟨61440, 0⟩⟩, [0, 1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩], ⟨30720, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 13744⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2032⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩], ⟨30720, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 13744⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨0, 23⟩], ⟨0, 16496⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨32992, 0⟩⟩, [9, 18, 19], [10, 20]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨25024, 0⟩⟩, [9, 10, 18, 19, 20], [11, 12, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1568, 0⟩⟩, [9, 10, 11, 15, 18, 19, 20, 24, 26, 27], [12, 13, 14, 16, 21, 22, 23, 25, 28, 29]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨16496, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨11040, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨19, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 47104⟩⟩, [13, 21], [14, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2032, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 18⟩, ⟨0, 9⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 47104⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 11040⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 5, 4, 4, 4, 4, 4, 4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 4, 4, 4, 4, 4, 4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 12, 12, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 8, 10, 10, 10, 9, 9, 9, 9, 9, 9], [8, 10, 10, 10, 9, 9, 9, 9, 9, 9], [10, 10, 10, 9, 9, 9, 9, 9, 9], [13, 15, 16, 16, 16, 16, 16, 16], [15, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [10, 17, 17, 18, 18], [17, 17, 18, 18], [0, 10, 10], [10, 10], [19], []],
    [VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨24, by decide⟩],
    95361238248333220909111946118393994161647902111709581105433281078683526712093840162947072⟩

end Goldbach.DS6.Finite
