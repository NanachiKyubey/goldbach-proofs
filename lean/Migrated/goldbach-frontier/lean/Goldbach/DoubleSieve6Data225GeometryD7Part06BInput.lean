import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk027Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13642, 14302, 14572, 15091, 15240, 15339, 16214], 29⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 4, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 10, 3, 4, 5, 6], ![0, 1, 10, 3, 7, 4, 6], ![0, 1, 10, 3, 7, 8, 6], ![0, 1, 10, 11, 7, 4, 6], ![0, 1, 10, 11, 7, 8, 6], ![0, 1, 10, 11, 12, 8, 6], ![0, 13, 14, 15, 12, 8, 6], ![0, 13, 14, 10, 3, 5, 6], ![0, 13, 14, 10, 3, 8, 6], ![0, 13, 14, 10, 12, 8, 6], ![0, 13, 10, 3, 4, 5, 6], ![0, 13, 10, 3, 7, 4, 6], ![0, 13, 10, 3, 7, 8, 6], ![0, 13, 10, 11, 7, 4, 6], ![0, 13, 10, 11, 7, 8, 6], ![0, 13, 10, 11, 12, 8, 6]], [
      ⟨⟨![⟨0, 42⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 19488⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 79⟩, ⟨0, 97⟩, ⟨0, 88⟩], ⟨0, 247504⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨79, 0⟩, ⟨125, 0⟩, ⟨60, 0⟩], ⟨247504, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [1, 5, 7, 11, 15, 17], [2, 6, 8, 12, 16, 18]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 19488⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 19488⟩⟩, [7, 8, 11, 12, 17, 18], [9, 13, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨74, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨151568, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 60⟩, ⟨0, 60⟩], ⟨0, 115424⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 60⟩], ⟨0, 134912⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 134912⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 7, 8, 8, 8, 8, 8, 8], [4, 6, 8, 8, 8, 8, 8, 8], [6, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10], [4, 10, 10, 10], [10, 10, 10], [4, 6], [6], []],
    [VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk010 massD7Chunk010_checked ⟨19, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226876468919617047955762560283750568245802208894031626345367758993013574422995059536331538432⟩

end Goldbach.DS6.Finite
