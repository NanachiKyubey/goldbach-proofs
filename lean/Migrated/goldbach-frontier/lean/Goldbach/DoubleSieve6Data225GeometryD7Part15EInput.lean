import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk075Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13382, 13603, 13915, 14095, 14706, 15373, 15726], 28⟩, [⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 10, 9, 8, 7, 6], ![0, 11, 12, 13, 3, 5, 6], ![0, 11, 12, 13, 3, 8, 6], ![0, 11, 12, 13, 14, 5, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 7, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 7, 6], ![0, 11, 2, 9, 8, 7, 6]], [
      ⟨⟨![⟨88, 0⟩, ⟨107, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨107, 0⟩, ⟨107, 0⟩], ⟨296784, 0⟩⟩, [0, 5, 8, 11], [1, 6, 9, 12]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨79, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩, ⟨107, 0⟩, ⟨79, 0⟩], ⟨239888, 0⟩⟩, [0, 1, 11, 12], [2, 13]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨79, 0⟩, ⟨74, 0⟩, ⟨46, 0⟩, ⟨107, 0⟩, ⟨79, 0⟩], ⟨239888, 0⟩⟩, [0, 1, 2, 11, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨46, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩], ⟨154544, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 37⟩], ⟨0, 62192⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 107⟩], ⟨0, 204432⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨70, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨70, 0⟩, ⟨107, 0⟩], ⟨204432, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨70, 0⟩, ⟨79, 0⟩], ⟨147536, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨92352, 0⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 6, 6, 6, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [0, 8, 7, 7, 7, 7], [8, 7, 7, 7, 7], [7, 7, 7, 7], [0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨21, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804264422360391221463500922982505614088022656897672973754092642993065752816136032322220325863424⟩

end Goldbach.DS6.Finite
