import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk054Packet : ChamberPacket 6 :=
  ⟨⟨⟨![14307, 14438, 15060, 15230, 15908, 16157, 16900], 30⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1058, 1076, 1132], 2⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![965, 965, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 7, 5, 6], ![0, 1, 2, 9, 7, 8, 6], ![0, 1, 2, 9, 10, 8, 6], ![0, 1, 11, 12, 4, 5, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 7, 5, 6], ![0, 1, 11, 3, 7, 8, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 7, 5, 6], ![0, 13, 2, 3, 7, 8, 6], ![0, 13, 2, 9, 7, 5, 6], ![0, 13, 2, 9, 7, 8, 6], ![0, 13, 2, 9, 10, 8, 6], ![0, 13, 14, 9, 7, 5, 6], ![0, 13, 14, 9, 7, 8, 6], ![0, 13, 14, 9, 10, 8, 6], ![0, 13, 14, 15, 10, 8, 6]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨19, 0⟩, ⟨0, 37⟩], ⟨0, 36576⟩⟩, [0, 7, 10], [1, 2, 8, 9, 11, 12]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [0, 1, 2, 10, 11, 12], [3, 4, 5, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨19, 0⟩, ⟨0, 37⟩], ⟨0, 36576⟩⟩, [1, 3, 8, 11, 13, 16], [2, 4, 9, 12, 14, 17]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [3, 4, 13, 14, 16, 17], [5, 15, 18]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨70, 0⟩, ⟨70, 0⟩, ⟨107, 0⟩, ⟨51, 0⟩], ⟨230416, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 74⟩, ⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 1, 1, 7, 7, 7, 7], [4, 1, 1, 1, 7, 7, 7, 7], [1, 1, 1, 7, 7, 7, 7], [4, 5, 7, 7, 7, 7], [5, 7, 7, 7, 7], [7, 7, 7, 7], [4, 5, 8], [5, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk034 massD7Chunk034_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk034 massD7Chunk034_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk034 massD7Chunk034_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk034 massD7Chunk034_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk034 massD7Chunk034_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk035 massD7Chunk035_checked ⟨14, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940253495317277638344608897597746131641129923704594843914113718026942100979513126050710763339776⟩

end Goldbach.DS6.Finite
