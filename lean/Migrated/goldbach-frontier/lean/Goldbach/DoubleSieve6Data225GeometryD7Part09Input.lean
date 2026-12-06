import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk041Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15816, 16214, 16483, 16589, 17491, 17823, 18384], 33⟩, [⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 3, 4, 5], ![0, 8, 9, 3, 4, 5, 6], ![0, 8, 9, 10, 3, 5, 6], ![0, 8, 9, 10, 11, 5, 6], ![0, 8, 9, 10, 11, 12, 6], ![0, 8, 13, 7, 3, 4, 5], ![0, 8, 13, 9, 10, 3, 5], ![0, 8, 13, 9, 10, 11, 5], ![0, 8, 13, 9, 3, 4, 5], ![0, 8, 2, 3, 4, 5, 6], ![0, 8, 2, 7, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 2, 3, 4, 5, 10], [1, 6, 7, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 37⟩], ⟨0, 62192⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 70⟩, ⟨0, 107⟩], ⟨0, 204432⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨70, 0⟩, ⟨79, 0⟩], ⟨147536, 0⟩⟩, [2, 3, 4, 5], [10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 107⟩], ⟨0, 204432⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 126⟩, ⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 126⟩, ⟨0, 107⟩], ⟨0, 344208⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 72⟩, ⟨0, 58⟩], ⟨0, 148952⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 42⟩, ⟨0, 5⟩, ⟨0, 33⟩, ⟨0, 14⟩, ⟨37, 0⟩], ⟨0, 23152⟩⟩, [6, 7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 18⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 44350⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨72, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨72, 0⟩, ⟨72, 0⟩], ⟨177400, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 0, 0, 0, 0, 3, 3], [4, 4, 0, 0, 0, 0, 3, 3], [5, 0, 0, 0, 0, 3, 3], [0, 0, 0, 0, 3, 3], [6, 6, 6, 7, 7], [8, 9, 7, 7], [9, 7, 7], [7, 7], [0], []],
    [VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk018 massD7Chunk018_checked ⟨22, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804264422360391221463500922982505614088022656897672973754103276817032032143119262778702568620032⟩

end Goldbach.DS6.Finite
