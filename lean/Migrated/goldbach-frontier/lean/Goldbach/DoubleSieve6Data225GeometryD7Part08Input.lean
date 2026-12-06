import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk036Packet : ChamberPacket 6 :=
  ⟨⟨⟨![23139, 23206, 24221, 24688, 24955, 25755, 26836], 48⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![2366, 2366, 2598, 2598, 2598, 2644, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 5], ![0, 1, 2, 3, 8, 4, 6], ![0, 9, 2, 3, 4, 5, 6], ![0, 9, 2, 3, 4, 7, 5], ![0, 9, 2, 3, 8, 4, 6], ![0, 9, 10, 3, 4, 5, 6], ![0, 9, 10, 3, 4, 7, 5], ![0, 9, 10, 3, 8, 4, 6], ![0, 9, 10, 11, 12, 5, 6], ![0, 9, 10, 11, 12, 13, 5], ![0, 9, 10, 11, 4, 5, 6], ![0, 9, 10, 11, 4, 7, 5], ![0, 9, 10, 11, 14, 13, 5], ![0, 9, 10, 11, 14, 7, 5], ![0, 9, 10, 15, 11, 12, 6], ![0, 9, 10, 15, 11, 4, 6], ![0, 9, 10, 15, 8, 4, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2496⟩⟩, [0, 3, 6, 9, 10, 11], [1, 4, 7, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14], [2, 5, 8, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 70⟩, ⟨0, 37⟩, ⟨0, 93⟩], ⟨0, 182480⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨56, 0⟩, ⟨42, 0⟩, ⟨19, 0⟩, ⟨0, 37⟩], ⟨45104, 0⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 93⟩, ⟨0, 93⟩], ⟨0, 287312⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨14, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 112⟩, ⟨0, 126⟩, ⟨0, 93⟩, ⟨0, 93⟩], ⟨0, 322256⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩], ⟨166424, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨65, 0⟩, ⟨72, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨166424, 0⟩⟩, [15, 16], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4, 4, 4, 4, 5, 5, 5], [1, 4, 4, 4, 4, 4, 4, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 0, 0, 1, 1, 1], [7, 7, 0, 0, 1, 1, 1], [0, 8, 8, 1, 1, 1], [8, 8, 1, 1, 1], [9, 1, 1, 1], [1, 1, 1], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk massD7Chunk014 massD7Chunk014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk014 massD7Chunk014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk014 massD7Chunk014_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨14, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628474393920800321250761459826782260028691111470800442654723589600582849762731195611115746754560⟩

end Goldbach.DS6.Finite
