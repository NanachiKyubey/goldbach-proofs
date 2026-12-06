import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk102Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15732, 15968, 16086, 16322, 17951, 18157, 18584], 33⟩, [⟨![965, 965, 965, 965, 1104, 1104, 1132], 2⟩, ⟨![1392, 1466, 1466, 1466, 1656, 1656, 1698], 3⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1619, 1619, 1698], 3⟩, ⟨![486, 486, 486, 486, 552, 552, 552], 1⟩, ⟨![965, 965, 965, 965, 1076, 1132, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 8, 5, 6], ![0, 1, 10, 11, 4, 5, 6], ![0, 1, 10, 11, 4, 7, 6], ![0, 1, 10, 11, 12, 7, 6], ![0, 1, 10, 3, 4, 5, 6], ![0, 1, 10, 3, 4, 7, 6], ![0, 1, 10, 3, 8, 5, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 5, 6], ![0, 13, 2, 9, 8, 5, 6], ![0, 13, 14, 9, 8, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 21⟩], ⟨0, 2760⟩⟩, [0, 4, 7, 10], [1, 5, 8, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 16⟩, ⟨21, 0⟩], ⟨2760, 0⟩⟩, [0, 1, 7, 8, 10, 11], [2, 9, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 16⟩, ⟨21, 0⟩], ⟨2760, 0⟩⟩, [0, 1, 2, 10, 11, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 28⟩, ⟨0, 65⟩], ⟨0, 136256⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨136256, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 28⟩, ⟨0, 65⟩], ⟨0, 136256⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨136256, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 16⟩, ⟨21, 0⟩], ⟨2760, 0⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 5, 6, 6, 6, 4, 4, 4, 4, 4], [5, 6, 6, 6, 4, 4, 4, 4, 4], [6, 6, 6, 4, 4, 4, 4, 4], [0, 1, 4, 4, 4, 4, 4], [1, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [0, 1, 2, 7], [1, 2, 7], [2, 7], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨8, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201938035163139049382996662560243068325358011621732196480716347248393334400004136441000615227686912⟩

end Goldbach.DS6.Finite
