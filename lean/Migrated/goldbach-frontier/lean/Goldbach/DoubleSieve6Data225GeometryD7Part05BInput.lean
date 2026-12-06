import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk022Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12334, 12846, 13226, 13366, 13625, 13701, 14502], 26⟩, [⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![508, 508, 508, 508, 508, 508, 552], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 8, 5, 6], ![0, 1, 10, 9, 8, 5, 6], ![0, 11, 12, 13, 14, 7, 6], ![0, 11, 12, 13, 4, 5, 6], ![0, 11, 12, 13, 4, 7, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 5, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 5, 6], ![0, 11, 2, 9, 8, 5, 6]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 65⟩, ⟨0, 23⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 133496⟩⟩, [0, 6, 8, 11], [1, 7, 9, 12]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨76600, 0⟩⟩, [0, 1, 8, 9, 11, 12], [2, 10, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨30, 0⟩, ⟨2, 0⟩], ⟨76600, 0⟩⟩, [0, 1, 2, 11, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩, ⟨0, 19⟩, ⟨0, 5⟩, ⟨4, 0⟩], ⟨21120, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨0, 2832⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨88, 0⟩, ⟨121, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨79, 0⟩], ⟨248704, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨32, 0⟩, ⟨23, 0⟩], ⟨134912, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨88, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨60, 0⟩, ⟨0, 5⟩], ⟨134912, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 7, 7], [0, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [0, 1, 7, 7, 7, 7], [1, 7, 7, 7, 7], [7, 7, 7, 7], [0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk007 massD7Chunk007_checked ⟨3, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226868519518510060272404356162276684266842447040712751234277229979294132283507799617529970688⟩

end Goldbach.DS6.Finite
