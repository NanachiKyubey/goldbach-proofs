import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk069Packet : ChamberPacket 6 :=
  ⟨⟨⟨![18395, 18508, 18994, 19285, 19553, 20633, 21432], 38⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![492, 492, 501, 501, 510, 538, 566], 1⟩, ⟨![993, 993, 1002, 1002, 1002, 1076, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 7, 5, 6], ![0, 1, 2, 9, 7, 8, 6], ![0, 1, 2, 9, 10, 8, 6], ![0, 1, 11, 9, 7, 5, 6], ![0, 1, 11, 9, 7, 8, 6], ![0, 1, 11, 9, 10, 8, 6], ![0, 1, 11, 12, 10, 8, 6], ![0, 13, 1, 2, 3, 7, 8], ![0, 13, 1, 2, 9, 7, 8], ![0, 13, 1, 2, 9, 10, 8], ![0, 13, 1, 11, 9, 7, 8], ![0, 13, 1, 11, 9, 10, 8], ![0, 13, 1, 11, 12, 10, 8], ![0, 13, 14, 2, 3, 7, 8], ![0, 13, 14, 2, 9, 7, 8], ![0, 13, 14, 2, 9, 10, 8], ![0, 13, 14, 15, 2, 9, 10]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨37, 0⟩, ⟨42, 0⟩, ⟨79, 0⟩], ⟨160528, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨23, 0⟩, ⟨79, 0⟩], ⟨160528, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨46736, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨74, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩], ⟨252880, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨60, 0⟩, ⟨79, 0⟩], ⟨252880, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨88, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩], ⟨139088, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨70, 0⟩, ⟨32, 0⟩, ⟨88, 0⟩], ⟨174640, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨51, 0⟩, ⟨0, 5⟩, ⟨14, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨60848, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 28⟩, ⟨5, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨107, 0⟩, ⟨69, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [11, 13], [12, 14]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨88, 0⟩, ⟨32, 0⟩, ⟨51, 0⟩, ⟨69, 0⟩, ⟨32, 0⟩], ⟨153200, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨23, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨23, 0⟩, ⟨79, 0⟩], ⟨160528, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 28⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 28⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨116, 0⟩, ⟨60, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨60, 0⟩, ⟨79, 0⟩], ⟨252880, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 8, 8, 8, 9, 9, 9, 9], [10, 8, 8, 8, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9], [11, 9, 9, 9, 9], [9, 9, 9, 9], [12, 12, 13], [14, 13], [13], []],
    [VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk040 massD7Chunk040_checked ⟨7, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628474393928570996819664376108775110989288272110203381567982786944521498548294796515385362350080⟩

end Goldbach.DS6.Finite
