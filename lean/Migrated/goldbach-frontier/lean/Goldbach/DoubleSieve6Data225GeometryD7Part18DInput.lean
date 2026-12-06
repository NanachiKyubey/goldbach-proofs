import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk089Packet : ChamberPacket 6 :=
  ⟨⟨⟨![14820, 15110, 15200, 15380, 16632, 17034, 17424], 31⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 4], ![0, 1, 2, 3, 7, 4, 6], ![0, 1, 2, 9, 10, 8, 4], ![0, 1, 2, 9, 7, 8, 4], ![0, 1, 2, 9, 7, 4, 6], ![0, 1, 11, 4, 12, 5, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 7, 8, 4], ![0, 1, 11, 3, 7, 4, 6], ![0, 13, 1, 2, 3, 7, 8], ![0, 13, 1, 2, 9, 10, 8], ![0, 13, 1, 2, 9, 7, 8], ![0, 13, 1, 11, 3, 7, 8], ![0, 13, 14, 11, 3, 7, 8]], [
      ⟨⟨![⟨51, 0⟩, ⟨84, 0⟩, ⟨28, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨93, 0⟩], ⟨184800, 0⟩⟩, [0, 7], [1, 2, 8, 9]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 4⟩, ⟨0, 60⟩, ⟨0, 32⟩, ⟨0, 37⟩, ⟨5, 0⟩], ⟨0, 82192⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩], ⟨82192, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26656, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 42⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [1, 4, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨46, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨187024, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨93, 0⟩], ⟨184800, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 30⟩, ⟨0, 16⟩, ⟨0, 44⟩, ⟨0, 23⟩], ⟨0, 81080⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨44, 0⟩, ⟨23, 0⟩], ⟨81080, 0⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨79, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨51, 0⟩], ⟨172320, 0⟩⟩, [10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨44, 0⟩], ⟨133496, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3], [6, 6, 6, 3, 3, 3, 3, 3], [0, 0, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [7, 7, 8, 9], [10, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk052 massD7Chunk052_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨6, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940121087978815896749001448627999528588847383061154552447032735209740859614494940950922493165568⟩

end Goldbach.DS6.Finite
