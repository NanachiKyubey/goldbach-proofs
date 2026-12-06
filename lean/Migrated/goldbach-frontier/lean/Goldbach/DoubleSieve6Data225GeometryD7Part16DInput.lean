import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk079Packet : ChamberPacket 6 :=
  ⟨⟨⟨![10840, 11238, 11328, 11508, 12242, 12752, 12892], 23⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 10, 9, 8, 7, 6], ![0, 2, 3, 8, 7, 6, 11], ![0, 2, 3, 8, 7, 11, 12], ![0, 2, 3, 8, 11, 12, 13], ![0, 2, 3, 4, 5, 6, 11], ![0, 2, 3, 4, 7, 6, 11], ![0, 2, 3, 4, 7, 11, 12], ![0, 2, 9, 11, 12, 14, 13], ![0, 2, 9, 8, 7, 6, 11], ![0, 2, 9, 8, 7, 11, 12], ![0, 2, 9, 8, 11, 12, 13]], [
      ⟨⟨![⟨22, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨22, 0⟩, ⟨15, 0⟩], ⟨52524, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨30, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨44, 0⟩, ⟨30, 0⟩], ⟨105048, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨30, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨44, 0⟩, ⟨30, 0⟩], ⟨95304, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨44, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨44, 0⟩, ⟨30, 0⟩], ⟨95304, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 20⟩], ⟨0, 32752⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 155152⟩⟩, [5, 9, 12], [6, 10, 13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 79⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 155152⟩⟩, [5, 6, 12, 13], [7, 14]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 111840⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨92352, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨111840, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨79, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨174640, 0⟩⟩, [11], [12, 13, 14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8], [9, 9, 8, 8, 8, 8], [5, 8, 8, 8, 8], [8, 8, 8, 8], [10, 10, 10], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD7Chunk045 massD7Chunk045_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨13, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804134052057905814353979742458447413986148990686665246055424560775629735070588865884449140637696⟩

end Goldbach.DS6.Finite
