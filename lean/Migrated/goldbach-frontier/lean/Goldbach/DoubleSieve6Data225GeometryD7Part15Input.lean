import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk071Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13333, 13437, 14060, 14268, 14631, 15317, 15754], 28⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 10, 9, 4, 5, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 7, 5, 6], ![0, 11, 12, 3, 7, 8, 6], ![0, 11, 12, 13, 7, 5, 6], ![0, 11, 12, 13, 7, 8, 6], ![0, 11, 12, 13, 14, 8, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 7, 5, 6], ![0, 11, 2, 3, 7, 8, 6], ![0, 11, 2, 9, 4, 5, 6]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 88⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 51⟩], ⟨0, 182992⟩⟩, [0, 5, 11], [1, 2, 6, 7, 12, 13]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨51, 0⟩], ⟨182992, 0⟩⟩, [0, 1, 2, 11, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨51, 0⟩], ⟨182992, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 88⟩, ⟨0, 107⟩], ⟨0, 296784⟩⟩, [1, 6, 8, 12], [2, 7, 9, 13]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 70⟩, ⟨0, 51⟩, ⟨0, 107⟩], ⟨0, 204432⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 5, 5, 5, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 6, 6, 6, 6], [4, 7, 6, 6, 6, 6], [7, 6, 6, 6, 6], [6, 6, 6, 6], [0, 0, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨10, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628473884661806237629239892715360183395159556747546434842043774200105872195670924845142322970624⟩

end Goldbach.DS6.Finite
