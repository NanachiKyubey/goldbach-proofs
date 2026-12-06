import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk037Packet : ChamberPacket 6 :=
  ⟨⟨⟨![17238, 17305, 18326, 18460, 18794, 19395, 20082], 36⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![2366, 2366, 2598, 2598, 2598, 2644, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 5], ![0, 8, 9, 3, 4, 5, 6], ![0, 8, 9, 3, 4, 7, 5], ![0, 8, 9, 10, 4, 5, 6], ![0, 8, 9, 10, 4, 7, 5], ![0, 8, 9, 10, 11, 5, 6], ![0, 8, 9, 10, 11, 12, 6], ![0, 8, 9, 10, 13, 7, 5], ![0, 8, 9, 10, 13, 11, 5], ![0, 8, 2, 3, 4, 5, 6], ![0, 8, 2, 3, 4, 7, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 2, 4, 6, 7, 10], [1, 3, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [2, 3, 4, 5, 6, 7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 70⟩, ⟨0, 51⟩, ⟨0, 107⟩], ⟨0, 204432⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩], ⟨23152, 0⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 107⟩, ⟨0, 107⟩], ⟨0, 344208⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 44350⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3], [0, 4, 4, 5, 5, 3, 3], [4, 4, 5, 5, 3, 3], [6, 0, 0, 3, 3], [0, 0, 3, 3], [7, 3, 3], [3, 3], [0], []],
    [VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk015 massD7Chunk015_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨3, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628473884661806237629239892715360183395159556747546434842054408024072151522654155301624565727232⟩

end Goldbach.DS6.Finite
