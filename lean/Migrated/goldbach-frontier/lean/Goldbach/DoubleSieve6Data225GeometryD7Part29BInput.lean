import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk142Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15681, 16072, 16365, 17025, 17355, 17506, 18796], 33⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1582, 1582, 1698], 3⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![486, 486, 486, 508, 530, 530, 574], 1⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 3, 8, 10], ![0, 1, 2, 9, 3, 5, 6], ![0, 1, 2, 9, 3, 8, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 4, 7, 6], ![0, 1, 11, 3, 8, 7, 6], ![0, 1, 11, 12, 3, 4, 5], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 7, 6], ![0, 13, 2, 9, 3, 8, 10], ![0, 13, 2, 9, 3, 5, 6], ![0, 13, 2, 9, 3, 8, 6], ![0, 13, 14, 2, 4, 5, 6], ![0, 13, 14, 2, 4, 7, 6], ![0, 13, 14, 2, 9, 5, 6], ![0, 13, 14, 15, 9, 5, 6]], [
      ⟨⟨![⟨14, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨11, 0⟩, ⟨0, 3⟩], ⟨28848, 0⟩⟩, [0, 10, 16], [1, 11, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨0, 65024⟩⟩, [0, 1, 4, 6, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 151568⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨44, 0⟩, ⟨21, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨75784, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨169856, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 9⟩, ⟨0, 32⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨0, 65024⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 7⟩, ⟨14, 0⟩], ⟨23368, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 32⟩, ⟨0, 78⟩, ⟨0, 46⟩, ⟨0, 55⟩, ⟨0, 97⟩], ⟨0, 180448⟩⟩, [10, 11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨16, 0⟩, ⟨39, 0⟩, ⟨23, 0⟩, ⟨30, 0⟩, ⟨46, 0⟩], ⟨90224, 0⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨74, 0⟩, ⟨120, 0⟩, ⟨88, 0⟩, ⟨97, 0⟩, ⟨97, 0⟩], ⟨285280, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 42⟩, ⟨0, 28⟩, ⟨4, 0⟩], ⟨0, 86544⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩, ⟨60, 0⟩, ⟨92, 0⟩], ⟨180448, 0⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 1, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 8, 9, 9, 9, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10], [11, 11, 10, 10, 10, 10], [8, 10, 10, 10, 10], [10, 10, 10, 10], [0, 12, 13], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨21, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686430924708555856238023846178804595292559193742961382037704194689307670268459841975484416⟩

end Goldbach.DS6.Finite
