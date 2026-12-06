import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk088Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12861, 12936, 13485, 13729, 14306, 14667, 15216], 27⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1058, 1076, 1132], 2⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 10, 9, 8, 7, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 7, 6], ![0, 11, 2, 9, 8, 7, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 7, 6], ![0, 11, 12, 13, 4, 5, 6], ![0, 11, 12, 13, 4, 7, 6], ![0, 11, 12, 13, 14, 5, 6]], [
      ⟨⟨![⟨19, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨84000, 0⟩⟩, [0, 5, 9, 12], [1, 6, 10, 13]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨84000, 0⟩⟩, [0, 1, 5, 6, 9, 10], [2, 7, 11]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 60⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 51⟩], ⟨0, 182992⟩⟩, [0, 1, 2, 5, 6, 7], [3, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨51, 0⟩], ⟨182992, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 84000⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 84000⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 1, 2, 5, 5, 5, 5, 5, 5], [1, 2, 5, 5, 5, 5, 5, 5], [2, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 1, 6, 6, 6], [1, 6, 6, 6], [6, 6, 6], [0, 7], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨15, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940253495317277638344608897597746131641129923704594843914103084202975821652529895594228520583168⟩

end Goldbach.DS6.Finite
