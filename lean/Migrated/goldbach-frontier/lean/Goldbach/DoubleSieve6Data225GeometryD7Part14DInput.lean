import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk070Packet : ChamberPacket 6 :=
  ⟨⟨⟨![17318, 17422, 17918, 18399, 18658, 19599, 20286], 36⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 8, 9, 6], ![0, 1, 2, 7, 8, 5, 6], ![0, 1, 2, 7, 4, 5, 6], ![0, 1, 10, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 7, 8, 9, 6], ![0, 11, 2, 7, 8, 5, 6], ![0, 11, 2, 7, 4, 5, 6], ![0, 11, 12, 13, 14, 9, 6], ![0, 11, 12, 13, 8, 9, 6], ![0, 11, 12, 13, 8, 5, 6], ![0, 11, 12, 7, 8, 9, 6], ![0, 11, 12, 7, 8, 5, 6], ![0, 11, 12, 7, 4, 5, 6]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 74⟩, ⟨0, 37⟩], ⟨0, 161040⟩⟩, [0, 5], [1, 2, 3, 6, 7, 8]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩], ⟨161040, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [1, 6, 10, 12], [2, 7, 11, 13]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨107, 0⟩, ⟨74, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [1, 2, 6, 7, 12, 13], [3, 8, 14]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨70, 0⟩, ⟨37, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 0, 5, 5, 5, 5, 5, 5], [3, 4, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7], [3, 7, 7, 7], [7, 7, 7], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨22, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628474393920800321250761459826782260028691111470800442654712955776616570435747965154633503997952⟩

end Goldbach.DS6.Finite
