import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk078Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12796, 13012, 13515, 13741, 14225, 14709, 15202], 27⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 4, 9, 5, 6], ![0, 1, 2, 4, 9, 10, 6], ![0, 1, 2, 4, 7, 10, 6], ![0, 1, 11, 4, 9, 5, 6], ![0, 1, 11, 4, 9, 10, 6], ![0, 1, 11, 4, 7, 10, 6], ![0, 1, 11, 12, 7, 10, 6], ![0, 13, 14, 15, 8, 5, 6], ![0, 13, 14, 2, 8, 5, 6], ![0, 13, 14, 2, 9, 5, 6], ![0, 13, 14, 2, 9, 10, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 5, 6], ![0, 13, 2, 4, 9, 5, 6], ![0, 13, 2, 4, 9, 10, 6], ![0, 13, 2, 4, 7, 10, 6]], [
      ⟨⟨![⟨69, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨258176, 0⟩⟩, [0, 3, 6, 12, 14, 17], [1, 4, 7, 13, 15, 18]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 165824⟩⟩, [0, 1, 14, 15], [2, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨165824, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨60, 0⟩], ⟨108928, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨92352, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩, ⟨88, 0⟩, ⟨60, 0⟩], ⟨201280, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨60, 0⟩, ⟨74, 0⟩, ⟨46, 0⟩, ⟨88, 0⟩, ⟨60, 0⟩], ⟨201280, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩], ⟨147536, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨165824, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨75184, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨51, 0⟩], ⟨182992, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 6, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 10, 9, 9, 9, 9, 9, 9], [0, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [0, 1, 11, 11, 11], [1, 11, 11, 11], [11, 11, 11], [0, 12], [12], []],
    [VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨22, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266459396367555949587191428194017038431531330105537522494909768864697108623820527755168055296⟩

end Goldbach.DS6.Finite
