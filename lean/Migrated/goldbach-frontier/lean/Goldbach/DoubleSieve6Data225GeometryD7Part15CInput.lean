import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk073Packet : ChamberPacket 6 :=
  ⟨⟨⟨![17944, 18128, 18359, 18645, 19135, 20151, 20838], 37⟩, [⟨![498, 498, 498, 498, 504, 538, 566], 1⟩, ⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![492, 492, 501, 501, 510, 538, 566], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 3, 4, 5, 6, 10], ![0, 1, 3, 4, 7, 11, 10], ![0, 1, 3, 4, 7, 6, 10], ![0, 1, 3, 8, 12, 11, 10], ![0, 1, 3, 8, 7, 11, 10], ![0, 1, 3, 8, 7, 6, 10], ![0, 13, 14, 4, 5, 6, 10], ![0, 13, 14, 4, 7, 11, 10], ![0, 13, 14, 4, 7, 6, 10], ![0, 13, 14, 15, 5, 6, 10], ![0, 13, 3, 4, 5, 6, 10], ![0, 13, 3, 4, 7, 11, 10], ![0, 13, 3, 4, 7, 6, 10], ![0, 13, 3, 8, 12, 11, 10], ![0, 13, 3, 8, 7, 11, 10], ![0, 13, 3, 8, 7, 6, 10]], [
      ⟨⟨![⟨0, 88⟩, ⟨0, 107⟩, ⟨0, 69⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 32⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 174640⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 70⟩, ⟨0, 23⟩, ⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 79⟩], ⟨0, 156352⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 5⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨99456, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33152, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 167536⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 75184⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨93, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨167536, 0⟩⟩, [5, 8], [6, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨56, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨75184, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 107⟩, ⟨0, 74⟩, ⟨0, 83⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [10, 14], [11, 12, 15, 16]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨79, 0⟩, ⟨46, 0⟩, ⟨55, 0⟩, ⟨88, 0⟩, ⟨60, 0⟩], ⟨210096, 0⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 14⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 20⟩], ⟨0, 39248⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨83, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [11, 15, 18], [12, 16, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 174640⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨46, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨174640, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 9, 10, 11, 11, 11, 11, 11, 11], [12, 10, 11, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [9, 9, 13, 13, 13], [12, 13, 13, 13], [13, 13, 13], [14, 14], [12], []],
    [VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨22, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804264931627155980653925406375920541682151372260329920480031655737481379168759903992463365242880⟩

end Goldbach.DS6.Finite
