import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk097Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11993, 12059, 12228, 12500, 13521, 13587, 14112], 25⟩, [⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1619, 1619, 1698], 3⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![487, 487, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 4, 5, 6], ![0, 1, 7, 8, 9, 5, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 11, 12, 13, 9, 5, 6], ![0, 11, 12, 13, 9, 10, 6], ![0, 11, 12, 13, 14, 10, 6], ![0, 11, 12, 8, 4, 5, 6], ![0, 11, 12, 8, 9, 5, 6], ![0, 11, 12, 8, 9, 10, 6], ![0, 11, 7, 3, 4, 5, 6], ![0, 11, 7, 8, 4, 5, 6], ![0, 11, 7, 8, 9, 5, 6], ![0, 11, 7, 8, 9, 10, 6]], [
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨33, 0⟩, ⟨107, 0⟩], ⟨238768, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩], ⟨114304, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 55⟩, ⟨19, 0⟩], ⟨0, 28224⟩⟩, [1, 11], [2, 3, 4, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 28224⟩⟩, [2, 8, 12], [3, 4, 9, 10, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 14112⟩⟩, [3, 5, 9, 13], [4, 6, 10, 14]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 38384⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨38384, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 7⟩], ⟨19192, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 5, 6, 6, 6, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [3, 3, 7, 7, 7, 7], [4, 7, 7, 7, 7], [7, 7, 7, 7], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨19, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940251458281301303858522629152057728690524889842931446371830949007701637784538908781054177312768⟩

end Goldbach.DS6.Finite
