import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk060Packet : ChamberPacket 6 :=
  ⟨⟨⟨![18395, 18456, 18573, 19808, 19874, 20252, 21442], 38⟩, [⟨![1420, 1420, 1420, 1614, 1614, 1614, 1698], 3⟩, ⟨![1466, 1466, 1466, 1545, 1545, 1614, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1582, 1582, 1698], 3⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![1466, 1466, 1466, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 9, 8, 7, 6], ![0, 1, 10, 9, 8, 7, 6], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 4, 7, 6], ![0, 11, 2, 3, 8, 7, 6], ![0, 11, 2, 9, 8, 7, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 4, 7, 6], ![0, 11, 12, 3, 8, 7, 6], ![0, 11, 12, 13, 4, 5, 6], ![0, 11, 12, 13, 4, 7, 6], ![0, 11, 12, 13, 14, 5, 6]], [
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨37, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨52416, 0⟩⟩, [0, 5, 9, 12], [1, 6, 10, 13]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 7⟩, ⟨0, 39⟩, ⟨0, 44⟩], ⟨0, 81080⟩⟩, [0, 1, 5, 6, 9, 10], [2, 7, 11]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 69⟩, ⟨0, 14⟩, ⟨0, 78⟩, ⟨0, 88⟩], ⟨0, 162160⟩⟩, [0, 1, 2, 5, 6, 7], [3, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 69⟩, ⟨0, 69⟩, ⟨0, 14⟩, ⟨0, 78⟩, ⟨0, 88⟩], ⟨0, 162160⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨69, 0⟩, ⟨69, 0⟩, ⟨14, 0⟩, ⟨83, 0⟩, ⟨83, 0⟩], ⟨162160, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨23, 0⟩, ⟨69, 0⟩, ⟨14, 0⟩, ⟨83, 0⟩, ⟨83, 0⟩], ⟨162160, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩, ⟨14, 0⟩, ⟨83, 0⟩, ⟨83, 0⟩], ⟨162160, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 74⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 104832⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 1, 2, 5, 5, 5, 5, 5, 5], [1, 2, 5, 5, 5, 5, 5, 5], [2, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 1, 6, 6, 6], [1, 6, 6, 6], [6, 6, 6], [0, 7], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨16, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254013030766740932503381350638453193141299632886780805590621132755699893585844715592402075648⟩

end Goldbach.DS6.Finite
