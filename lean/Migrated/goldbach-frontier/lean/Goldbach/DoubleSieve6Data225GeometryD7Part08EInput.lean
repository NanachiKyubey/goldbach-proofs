import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk040Packet : ChamberPacket 6 :=
  ⟨⟨⟨![20744, 21152, 21368, 21762, 22621, 23147, 24006], 43⟩, [⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 5], ![0, 1, 2, 8, 3, 4, 6], ![0, 9, 10, 11, 12, 5, 6], ![0, 9, 10, 11, 12, 13, 5], ![0, 9, 10, 11, 4, 5, 6], ![0, 9, 10, 11, 4, 7, 5], ![0, 9, 10, 11, 14, 13, 5], ![0, 9, 10, 11, 14, 7, 5], ![0, 9, 10, 3, 4, 5, 6], ![0, 9, 10, 3, 4, 7, 5], ![0, 9, 15, 8, 3, 4, 6], ![0, 9, 15, 10, 11, 12, 6], ![0, 9, 15, 10, 11, 4, 6], ![0, 9, 15, 10, 3, 4, 6], ![0, 9, 2, 3, 4, 5, 6], ![0, 9, 2, 3, 4, 7, 5], ![0, 9, 2, 8, 3, 4, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2496⟩⟩, [0, 3, 4, 5, 9, 15], [1, 6, 7, 8, 10, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16], [2, 11, 12, 13, 14, 17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 23⟩], ⟨0, 40240⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 98⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 98⟩, ⟨0, 93⟩], ⟨0, 287312⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨14, 0⟩, ⟨93, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨70, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨42, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨56, 0⟩, ⟨65, 0⟩], ⟨125584, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 126⟩, ⟨0, 93⟩, ⟨0, 107⟩, ⟨0, 112⟩, ⟨0, 93⟩], ⟨0, 322256⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 23⟩, ⟨0, 30⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 137976⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 42⟩, ⟨0, 33⟩, ⟨0, 19⟩, ⟨0, 28⟩, ⟨23, 0⟩], ⟨0, 45104⟩⟩, [11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩], ⟨166424, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨72, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩], ⟨166424, 0⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 4, 0, 0, 5, 5, 1, 1, 1, 1, 6, 6, 6], [4, 4, 0, 0, 5, 5, 1, 1, 1, 1, 6, 6, 6], [0, 7, 7, 5, 5, 1, 1, 1, 1, 6, 6, 6], [7, 7, 5, 5, 1, 1, 1, 1, 6, 6, 6], [8, 5, 5, 1, 1, 1, 1, 6, 6, 6], [5, 5, 1, 1, 1, 1, 6, 6, 6], [0, 1, 1, 1, 1, 6, 6, 6], [1, 1, 1, 1, 6, 6, 6], [9, 9, 9, 10, 10, 10], [11, 12, 10, 10, 10], [12, 10, 10, 10], [10, 10, 10], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk017 massD7Chunk017_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨10, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804264931619385305085022490093927690721554211620926981566772458393542730383196303088193749647360⟩

end Goldbach.DS6.Finite
