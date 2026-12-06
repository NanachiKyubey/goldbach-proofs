import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk076Packet : ChamberPacket 6 :=
  ⟨⟨⟨![16419, 16598, 16946, 17255, 17589, 18411, 19182], 34⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![492, 492, 501, 501, 510, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 2, 9, 4, 7, 6], ![0, 1, 2, 9, 10, 7, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 4, 7, 6], ![0, 1, 11, 3, 8, 5, 6], ![0, 1, 11, 12, 8, 5, 6], ![0, 13, 1, 11, 3, 4, 7], ![0, 13, 1, 2, 3, 4, 7], ![0, 13, 1, 2, 9, 4, 7], ![0, 13, 1, 2, 9, 10, 7], ![0, 13, 14, 11, 3, 4, 7]], [
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨74, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩], ⟨252880, 0⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 37⟩, ⟨0, 42⟩, ⟨0, 79⟩], ⟨0, 160528⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨60, 0⟩], ⟨121920, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩], ⟨0, 103632⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨88, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩], ⟨214272, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 28⟩, ⟨0, 42⟩, ⟨0, 70⟩], ⟨0, 142240⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩, ⟨42, 0⟩, ⟨32, 0⟩, ⟨60, 0⟩], ⟨117744, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 42⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 71008⟩⟩, [10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨51, 0⟩, ⟨32, 0⟩, ⟨51, 0⟩, ⟨32, 0⟩, ⟨69, 0⟩], ⟨136032, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨88, 0⟩, ⟨69, 0⟩, ⟨88, 0⟩, ⟨69, 0⟩, ⟨69, 0⟩], ⟨228384, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 1, 6, 4, 4, 4, 4, 4], [1, 6, 4, 4, 4, 4, 4], [6, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [7, 7, 7, 8], [9, 9, 8], [10, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk044 massD7Chunk044_checked ⟨10, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266968663132315140011674821608944632560246692762484248433922513280323461247692197998207434752⟩

end Goldbach.DS6.Finite
