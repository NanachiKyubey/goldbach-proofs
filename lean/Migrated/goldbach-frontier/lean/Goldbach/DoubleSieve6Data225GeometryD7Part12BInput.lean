import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk057Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15459, 15586, 15703, 16605, 16737, 17064, 18046], 32⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1582, 1582, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 10, 2, 3, 4, 5], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 7, 6], ![0, 11, 2, 9, 8, 7, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 7, 6], ![0, 11, 12, 13, 4, 5, 6], ![0, 11, 12, 13, 4, 7, 6], ![0, 11, 12, 13, 14, 5, 6]], [
      ⟨⟨![⟨88, 0⟩, ⟨33, 0⟩, ⟨79, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩, ⟨51, 0⟩], ⟨201968, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 9⟩, ⟨0, 32⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨0, 65024⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨0, 65024⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 21⟩, ⟨0, 44⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 30⟩], ⟨0, 110128⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨11, 0⟩, ⟨0, 3⟩], ⟨28848, 0⟩⟩, [5, 9, 12], [6, 10, 13]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 46⟩, ⟨0, 55⟩, ⟨0, 97⟩], ⟨0, 180448⟩⟩, [5, 6, 9, 10], [7, 11]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 32⟩, ⟨0, 78⟩, ⟨0, 46⟩, ⟨0, 55⟩, ⟨0, 97⟩], ⟨0, 180448⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨16, 0⟩, ⟨39, 0⟩, ⟨23, 0⟩, ⟨30, 0⟩, ⟨46, 0⟩], ⟨90224, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩, ⟨60, 0⟩, ⟨92, 0⟩], ⟨180448, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 42⟩, ⟨0, 28⟩, ⟨4, 0⟩], ⟨0, 86544⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [5, 6, 9, 9, 9], [6, 9, 9, 9], [9, 9, 9], [5, 10], [10], []],
    [VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk036 massD7Chunk036_checked ⟨18, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254012533443504522716739195282533119237598829105109515163821300371446774276484980872604286976⟩

end Goldbach.DS6.Finite
