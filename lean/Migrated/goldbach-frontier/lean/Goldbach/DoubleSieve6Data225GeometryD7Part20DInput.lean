import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk100Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15190, 15526, 15653, 15907, 17371, 17521, 18032], 32⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1619, 1619, 1698], 3⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1656, 1656, 1698], 3⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 6, 8], ![0, 1, 2, 9, 7, 5, 6], ![0, 1, 2, 9, 7, 6, 8], ![0, 1, 2, 9, 6, 8, 10], ![0, 1, 11, 12, 4, 5, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 7, 5, 6], ![0, 1, 11, 3, 7, 6, 8], ![0, 13, 14, 2, 3, 4, 5], ![0, 13, 14, 2, 3, 7, 5], ![0, 13, 14, 2, 9, 7, 5], ![0, 13, 14, 15, 9, 7, 5], ![0, 13, 1, 2, 3, 4, 5], ![0, 13, 1, 2, 3, 7, 5], ![0, 13, 1, 2, 9, 7, 5], ![0, 13, 1, 11, 12, 4, 5], ![0, 13, 1, 11, 3, 4, 5], ![0, 13, 1, 11, 3, 7, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 42⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 88⟩, ⟨0, 14⟩], ⟨0, 79968⟩⟩, [0, 7], [1, 2, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 21⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨0, 7⟩], ⟨0, 41144⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 92352⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26656, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 42⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [1, 3, 8], [2, 4, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 42⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 82288⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨46, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩, ⟨74, 0⟩], ⟨187024, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 0⟩⟩, [10, 14, 18], [11, 15, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 2320⟩⟩, [10, 11, 14, 15], [12, 16]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨28, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 2320⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 83⟩, ⟨0, 116⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 51⟩, ⟨0, 125⟩], ⟨0, 264672⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 83⟩, ⟨0, 88⟩, ⟨0, 102⟩, ⟨0, 74⟩, ⟨0, 51⟩, ⟨0, 125⟩], ⟨0, 264672⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨88, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨125, 0⟩], ⟨266992, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 9, 10, 10, 10, 10, 10, 10], [8, 9, 10, 10, 10, 10, 10, 10], [9, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [7, 8, 11, 11, 11], [8, 11, 11, 11], [11, 11, 11], [12, 12], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk055 massD7Chunk055_checked ⟨16, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940121087978815896749001448627999528588651223631923718673162866790265620038991742343282992087040⟩

end Goldbach.DS6.Finite
