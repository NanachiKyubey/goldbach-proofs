import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk023Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12258, 12770, 13150, 13442, 13701, 13777, 14502], 26⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 8, 5, 6], ![0, 1, 10, 9, 8, 5, 6], ![0, 11, 12, 13, 4, 5, 6], ![0, 11, 12, 13, 4, 7, 6], ![0, 11, 12, 13, 14, 7, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 5, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 5, 6], ![0, 11, 2, 9, 8, 5, 6]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 65⟩, ⟨0, 44⟩, ⟨0, 65⟩, ⟨0, 65⟩], ⟨0, 166424⟩⟩, [0, 5, 8, 11], [1, 6, 9, 12]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨109528, 0⟩⟩, [0, 1, 8, 9, 11, 12], [2, 10, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨109528, 0⟩⟩, [0, 1, 2, 11, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨86976, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 88⟩, ⟨0, 121⟩, ⟨0, 79⟩, ⟨0, 130⟩, ⟨0, 121⟩], ⟨0, 314560⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨65, 0⟩, ⟨79, 0⟩, ⟨74, 0⟩, ⟨65, 0⟩], ⟨200768, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨65, 0⟩, ⟨79, 0⟩, ⟨102, 0⟩, ⟨37, 0⟩], ⟨200768, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 6, 6, 6, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [0, 1, 7, 7, 7, 7], [1, 7, 7, 7, 7], [7, 7, 7, 7], [0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨18, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226868511747834491369488074169425723669681807637773837964446062074366019736676438865671618560⟩

end Goldbach.DS6.Finite
