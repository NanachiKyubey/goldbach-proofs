import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk044Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12813, 13048, 13587, 13739, 14259, 14566, 15188], 27⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 10, 5, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 2, 9, 4, 7, 6], ![0, 1, 9, 11, 10, 5, 6], ![0, 1, 9, 12, 11, 5, 6], ![0, 1, 9, 12, 4, 5, 6], ![0, 1, 9, 12, 4, 7, 6], ![0, 13, 9, 11, 10, 5, 6], ![0, 13, 9, 12, 11, 5, 6], ![0, 13, 9, 12, 4, 5, 6], ![0, 13, 9, 12, 4, 7, 6], ![0, 13, 14, 11, 10, 5, 6]], [
      ⟨⟨![⟨0, 88⟩, ⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 88⟩], ⟨0, 305600⟩⟩, [0, 4, 8, 12], [1, 5, 9, 13]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 107⟩, ⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 107⟩, ⟨0, 79⟩], ⟨0, 287312⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩], ⟨147536, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 165824⟩⟩, [3, 7, 11], [4, 5, 8, 9, 12, 13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 75184⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 165824⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨60, 0⟩], ⟨108928, 0⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4], [6, 6, 6, 4, 4, 4, 4, 4], [5, 5, 4, 4, 4, 4, 4], [0, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [7, 7, 7, 8], [5, 5, 8], [0, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk021 massD7Chunk021_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk022 massD7Chunk022_checked ⟨5, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266459396367555949587191428194017038431531330105537522505543592830976435607050984237410811904⟩

end Goldbach.DS6.Finite
