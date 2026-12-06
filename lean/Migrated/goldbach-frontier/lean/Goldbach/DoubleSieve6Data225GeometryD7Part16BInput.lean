import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk077Packet : ChamberPacket 6 :=
  ⟨⟨⟨![16799, 16997, 17364, 17881, 18234, 18991, 19734], 35⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 2, 9, 4, 7, 6], ![0, 1, 2, 9, 10, 7, 6], ![0, 1, 11, 12, 10, 7, 6], ![0, 1, 11, 9, 4, 5, 6], ![0, 1, 11, 9, 4, 7, 6], ![0, 1, 11, 9, 10, 7, 6], ![0, 13, 14, 3, 4, 5, 6], ![0, 13, 14, 3, 4, 7, 6], ![0, 13, 14, 3, 8, 5, 6], ![0, 13, 14, 15, 8, 5, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 5, 6], ![0, 13, 2, 9, 4, 5, 6], ![0, 13, 2, 9, 4, 7, 6], ![0, 13, 2, 9, 10, 7, 6]], [
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [0, 3, 7, 10, 14, 17], [1, 4, 8, 11, 15, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 93⟩], ⟨0, 182480⟩⟩, [0, 1, 10, 11, 14, 15], [2, 12, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨143872, 0⟩⟩, [0, 1, 2, 14, 15, 16], [3, 4, 5, 17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨86976, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨88, 0⟩, ⟨74, 0⟩, ⟨88, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩], ⟨236224, 0⟩⟩, [3, 4, 7, 8, 17, 18], [5, 9, 19]⟩,
      ⟨⟨![⟨0, 69⟩, ⟨0, 60⟩, ⟨0, 46⟩, ⟨0, 60⟩, ⟨0, 74⟩, ⟨0, 46⟩], ⟨0, 179328⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 42⟩, ⟨0, 56⟩, ⟨0, 84⟩], ⟨0, 164192⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨125584, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 1, 7, 8, 8, 8, 8, 8, 8], [1, 7, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨2, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266968655361639571108758539616093671963086053359545335164091345375395348700860837246349082624⟩

end Goldbach.DS6.Finite
