import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk085Packet : ChamberPacket 6 :=
  ⟨⟨⟨![19770, 19883, 20274, 20472, 21768, 22345, 23088], 41⟩, [⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1058, 1076, 1132], 2⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![487, 487, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 2, 9, 4, 7, 6], ![0, 1, 2, 9, 10, 5, 6], ![0, 1, 3, 4, 5, 11, 12], ![0, 1, 3, 4, 5, 6, 12], ![0, 1, 3, 4, 7, 6, 12], ![0, 1, 3, 8, 7, 6, 12], ![0, 1, 13, 9, 4, 5, 6], ![0, 1, 13, 9, 4, 7, 6], ![0, 1, 13, 9, 10, 5, 6], ![0, 1, 13, 4, 5, 11, 12], ![0, 1, 13, 4, 5, 6, 12], ![0, 1, 13, 4, 7, 6, 12], ![0, 1, 13, 14, 10, 5, 6], ![0, 1, 13, 14, 5, 11, 12], ![0, 1, 13, 14, 5, 6, 12], ![0, 1, 13, 14, 15, 11, 12], ![0, 16, 17, 14, 10, 5, 6], ![0, 16, 17, 14, 5, 11, 12], ![0, 16, 17, 14, 5, 6, 12], ![0, 16, 17, 14, 15, 11, 12], ![0, 16, 17, 18, 15, 11, 12], ![0, 16, 13, 9, 4, 5, 6], ![0, 16, 13, 9, 4, 7, 6], ![0, 16, 13, 9, 10, 5, 6], ![0, 16, 13, 4, 5, 11, 12], ![0, 16, 13, 4, 5, 6, 12], ![0, 16, 13, 4, 7, 6, 12], ![0, 16, 13, 14, 10, 5, 6], ![0, 16, 13, 14, 5, 11, 12], ![0, 16, 13, 14, 5, 6, 12], ![0, 16, 13, 14, 15, 11, 12]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 29792⟩⟩, [0, 3, 10, 25], [1, 4, 11, 26]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 116⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 107⟩, ⟨0, 107⟩], ⟨0, 296784⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨116, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨107, 0⟩, ⟨107, 0⟩], ⟨296784, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4064⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12, 16, 20, 25, 26, 27, 31], [6, 7, 8, 9, 13, 14, 15, 17, 18, 21, 22, 28, 29, 30, 32, 33]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨32, 0⟩, ⟨60, 0⟩, ⟨32, 0⟩, ⟨65, 0⟩, ⟨23, 0⟩], ⟨126096, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨28, 0⟩], ⟨136256, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨28, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨29792, 0⟩⟩, [3, 4, 10, 11, 25, 26], [5, 12, 27]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨55, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩], ⟨120576, 0⟩⟩, [6, 13, 17, 21, 28, 32], [7, 14, 18, 22, 29, 33]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨18, 0⟩, ⟨55, 0⟩], ⟨120576, 0⟩⟩, [6, 7, 13, 14, 28, 29], [8, 15, 30]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 70⟩, ⟨0, 33⟩], ⟨0, 146416⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨70, 0⟩, ⟨33, 0⟩], ⟨146416, 0⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 28⟩, ⟨0, 56⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 140896⟩⟩, [10, 11, 12, 25, 26, 27], [16, 17, 18, 19, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 18⟩, ⟨0, 55⟩], ⟨0, 120576⟩⟩, [13, 14, 15, 28, 29, 30], [16, 17, 18, 19, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 28⟩, ⟨0, 56⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 140896⟩⟩, [16, 20, 31], [19, 23, 34]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 55⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 18⟩, ⟨0, 55⟩], ⟨0, 120576⟩⟩, [17, 18, 21, 22, 32, 33], [19, 23, 34]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 60⟩], ⟨0, 130736⟩⟩, [20, 21, 22, 23], [24]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩, ⟨60, 0⟩], ⟨130736, 0⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 3, 3, 3, 11, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 11, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 11, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 13, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [7, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [0, 6, 3, 3, 3, 11, 11, 11, 11], [6, 3, 3, 3, 11, 11, 11, 11], [3, 3, 3, 11, 11, 11, 11], [7, 8, 12, 12, 12, 12], [8, 12, 12, 12, 12], [12, 12, 12, 12], [3, 3, 13], [7, 14], [14], []],
    [VerifiedMassRow.fromChunk massD7Chunk049 massD7Chunk049_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk049 massD7Chunk049_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk049 massD7Chunk049_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk049 massD7Chunk049_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk050 massD7Chunk050_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk051 massD7Chunk051_checked ⟨5, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940251458281301303858522629152057728690721049272162280145700817427176877360042107388693678391296⟩

end Goldbach.DS6.Finite
