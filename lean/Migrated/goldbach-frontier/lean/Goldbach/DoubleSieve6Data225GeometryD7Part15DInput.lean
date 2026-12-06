import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk074Packet : ChamberPacket 6 :=
  ⟨⟨⟨![17362, 17565, 17787, 18235, 18738, 19655, 20258], 36⟩, [⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1039, 1095, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 8, 9, 6], ![0, 1, 2, 7, 8, 5, 6], ![0, 1, 2, 7, 4, 5, 6], ![0, 1, 10, 3, 4, 5, 6], ![0, 11, 12, 13, 14, 9, 6], ![0, 11, 12, 13, 8, 9, 6], ![0, 11, 12, 13, 8, 5, 6], ![0, 11, 12, 7, 8, 9, 6], ![0, 11, 12, 7, 8, 5, 6], ![0, 11, 12, 7, 4, 5, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 7, 8, 9, 6], ![0, 11, 2, 7, 8, 5, 6], ![0, 11, 2, 7, 4, 5, 6]], [
      ⟨⟨![⟨0, 88⟩, ⟨0, 79⟩, ⟨0, 46⟩, ⟨0, 60⟩, ⟨0, 93⟩, ⟨0, 65⟩], ⟨0, 217936⟩⟩, [0, 11], [1, 2, 3, 12, 13, 14]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩, ⟨60, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨132592, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 23⟩], ⟨0, 40240⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [1, 6, 8, 12], [2, 7, 9, 13]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨107, 0⟩, ⟨74, 0⟩, ⟨88, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩], ⟨274832, 0⟩⟩, [1, 2, 8, 9, 12, 13], [3, 10, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨70, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩, ⟨93, 0⟩], ⟨182480, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨42, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨56, 0⟩, ⟨65, 0⟩], ⟨125584, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7], [3, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [3, 4, 7, 7, 7, 7], [4, 7, 7, 7, 7], [7, 7, 7, 7], [0, 0, 0], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk043 massD7Chunk043_checked ⟨6, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804264931619385305085022490093927690721554211620926981566761824569576451056213072631711506890752⟩

end Goldbach.DS6.Finite
