import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk066Packet : ChamberPacket 6 :=
  ⟨⟨⟨![18499, 18589, 18879, 19147, 19537, 20759, 21390], 38⟩, [⟨![492, 492, 501, 501, 510, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![498, 498, 498, 498, 504, 538, 566], 1⟩, ⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![993, 993, 1002, 1002, 1002, 1076, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 4, 5, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 1, 7, 8, 9, 5, 6], ![0, 11, 7, 3, 4, 5, 6], ![0, 11, 7, 8, 4, 5, 6], ![0, 11, 7, 8, 9, 10, 6], ![0, 11, 7, 8, 9, 5, 6], ![0, 11, 12, 8, 4, 5, 6], ![0, 11, 12, 8, 9, 10, 6], ![0, 11, 12, 8, 9, 5, 6], ![0, 11, 12, 13, 8, 4, 5], ![0, 11, 12, 13, 8, 9, 5], ![0, 11, 12, 13, 14, 9, 5]], [
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 37⟩, ⟨0, 27⟩, ⟨0, 46⟩, ⟨10, 0⟩], ⟨0, 67856⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩, ⟨0, 9⟩, ⟨10, 0⟩], ⟨24496, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 27⟩, ⟨0, 88⟩, ⟨0, 32⟩], ⟨0, 153200⟩⟩, [1, 5], [2, 3, 4, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 27⟩, ⟨0, 88⟩, ⟨0, 32⟩], ⟨0, 153200⟩⟩, [2, 6], [3, 4, 7, 8]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨83, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [3, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨10, 0⟩, ⟨0, 51⟩, ⟨0, 32⟩], ⟨0, 60848⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 92352⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 32⟩], ⟨0, 60848⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨37, 0⟩, ⟨56, 0⟩], ⟨206144, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 4⟩], ⟨0, 19150⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 32⟩], ⟨0, 60848⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 5, 5, 5, 5, 5, 5], [3, 3, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7], [8, 7, 7, 7], [7, 7, 7], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk039 massD7Chunk039_checked ⟨6, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628472356892594662333578107663086708038879397677770817799580520168722554255807008309850520158208⟩

end Goldbach.DS6.Finite
