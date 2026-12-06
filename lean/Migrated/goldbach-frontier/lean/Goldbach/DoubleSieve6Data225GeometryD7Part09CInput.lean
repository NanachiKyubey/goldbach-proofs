import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk043Packet : ChamberPacket 6 :=
  ⟨⟨⟨![19202, 19447, 19971, 20480, 20934, 21458, 22508], 40⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 5], ![0, 1, 2, 8, 9, 5, 6], ![0, 1, 2, 8, 9, 10, 5], ![0, 1, 2, 8, 11, 10, 5], ![0, 1, 2, 8, 11, 7, 5], ![0, 1, 2, 8, 4, 5, 6], ![0, 1, 2, 8, 4, 7, 5], ![0, 1, 12, 3, 4, 5, 6], ![0, 1, 12, 3, 4, 7, 5], ![0, 13, 14, 15, 9, 5, 6], ![0, 13, 14, 15, 9, 10, 5], ![0, 13, 14, 15, 16, 10, 5], ![0, 13, 14, 17, 11, 10, 5], ![0, 13, 14, 17, 11, 7, 5], ![0, 13, 14, 17, 16, 10, 5], ![0, 13, 14, 8, 9, 5, 6], ![0, 13, 14, 8, 9, 10, 5], ![0, 13, 14, 8, 11, 10, 5], ![0, 13, 14, 8, 11, 7, 5], ![0, 13, 14, 8, 4, 5, 6], ![0, 13, 14, 8, 4, 7, 5], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 5], ![0, 13, 2, 8, 9, 5, 6], ![0, 13, 2, 8, 9, 10, 5], ![0, 13, 2, 8, 11, 10, 5], ![0, 13, 2, 8, 11, 7, 5], ![0, 13, 2, 8, 4, 5, 6], ![0, 13, 2, 8, 4, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 464⟩⟩, [0, 2, 3, 6, 8, 10, 11, 12, 16, 17, 20, 22, 24, 25, 28], [1, 4, 5, 7, 9, 13, 14, 15, 18, 19, 21, 23, 26, 27, 29]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 143872⟩⟩, [0, 1, 22, 23], [2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨86976, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 88⟩], ⟨0, 277152⟩⟩, [2, 10, 16, 24], [3, 11, 17, 25]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨51, 0⟩, ⟨93, 0⟩, ⟨51, 0⟩, ⟨93, 0⟩, ⟨130, 0⟩], ⟨257664, 0⟩⟩, [2, 3, 16, 17, 24, 25], [6, 7, 20, 21, 28, 29]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [4, 13, 18, 26], [5, 14, 19, 27]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨107, 0⟩, ⟨93, 0⟩, ⟨107, 0⟩, ⟨93, 0⟩, ⟨74, 0⟩], ⟨283648, 0⟩⟩, [4, 5, 18, 19, 26, 27], [6, 7, 20, 21, 28, 29]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 93⟩, ⟨0, 84⟩, ⟨0, 84⟩, ⟨0, 93⟩, ⟨0, 79⟩], ⟨0, 258864⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨51, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨93, 0⟩, ⟨121, 0⟩], ⟨239376, 0⟩⟩, [10, 11, 12], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨125584, 0⟩⟩, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 88⟩, ⟨0, 84⟩, ⟨0, 79⟩, ⟨0, 93⟩, ⟨0, 84⟩], ⟨0, 256544⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨107, 0⟩, ⟨84, 0⟩, ⟨98, 0⟩, ⟨93, 0⟩, ⟨65, 0⟩], ⟨265360, 0⟩⟩, [13, 14, 15], [16, 17, 18, 19, 20, 21]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 0, 0, 5, 5, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 5, 5, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 7, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 8, 0, 0, 0, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [8, 0, 0, 0, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [0, 0, 0, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [6, 11, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10], [4, 0, 0, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10], [0, 0, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10], [6, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10], [7, 7, 10, 10, 10, 10, 10, 10, 10, 10], [0, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 0, 0, 5, 5], [0, 0, 5, 5], [6, 7, 7], [7, 7], [0], []],
    [VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk020 massD7Chunk020_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨13, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266968655361639571108758539616093671963086053359545335174725169341674675684091293728591839232⟩

end Goldbach.DS6.Finite
