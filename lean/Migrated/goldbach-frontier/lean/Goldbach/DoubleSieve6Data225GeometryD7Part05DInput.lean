import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk024Packet : ChamberPacket 6 :=
  ⟨⟨⟨![10262, 10774, 11174, 11326, 11661, 11737, 12266], 22⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 9, 3, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 1, 7, 8, 3, 5, 6], ![0, 11, 12, 13, 14, 10, 6], ![0, 11, 12, 13, 8, 10, 6], ![0, 11, 12, 13, 8, 5, 6], ![0, 11, 12, 7, 8, 10, 6], ![0, 11, 12, 7, 8, 5, 6], ![0, 11, 12, 7, 4, 5, 6], ![0, 11, 7, 3, 4, 5, 6], ![0, 11, 7, 8, 9, 3, 6], ![0, 11, 7, 8, 9, 10, 6], ![0, 11, 7, 8, 3, 5, 6]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 60⟩], ⟨0, 108928⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 44⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 58⟩, ⟨0, 30⟩], ⟨0, 120504⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 30126⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨44, 0⟩], ⟨120504, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨88, 0⟩, ⟨79, 0⟩], ⟨222720, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩, ⟨51, 0⟩], ⟨222720, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨30126, 0⟩⟩, [6, 8], [7, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨29, 0⟩, ⟨15, 0⟩], ⟨60252, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 65⟩, ⟨0, 9⟩], ⟨0, 150368⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨65, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨150368, 0⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [8, 9, 7, 7, 7, 7], [9, 7, 7, 7, 7], [7, 7, 7, 7], [10, 10, 10], [3, 11], [11], []],
    [VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk008 massD7Chunk008_checked ⟨13, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226359252753750869847920962747349090138127084383766025295264485563667779659636129374490591232⟩

end Goldbach.DS6.Finite
