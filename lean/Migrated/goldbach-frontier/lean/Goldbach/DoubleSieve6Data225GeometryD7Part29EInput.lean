import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk145Packet : ChamberPacket 6 :=
  ⟨⟨⟨![20649, 20798, 21091, 22436, 22524, 22726, 24576], 43⟩, [⟨![1420, 1420, 1420, 1614, 1614, 1614, 1698], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1466, 1466, 1466, 1545, 1545, 1614, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![1466, 1466, 1466, 1540, 1550, 1614, 1698], 3⟩, ⟨![1466, 1466, 1466, 1540, 1582, 1582, 1698], 3⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![1466, 1466, 1466, 1568, 1568, 1568, 1698], 3⟩, ⟨![486, 486, 486, 508, 530, 530, 574], 1⟩, ⟨![4352, 4352, 4352, 4704, 4704, 4704, 5232], 9⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![478, 478, 478, 524, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 3, 5, 6, 9], ![0, 1, 2, 3, 8, 10, 9], ![0, 1, 2, 3, 8, 6, 9], ![0, 1, 3, 4, 11, 5, 6], ![0, 1, 3, 4, 11, 12, 6], ![0, 1, 3, 4, 7, 12, 6], ![0, 1, 3, 8, 7, 12, 6], ![0, 13, 1, 2, 4, 5, 6], ![0, 13, 1, 2, 4, 7, 6], ![0, 13, 1, 2, 5, 6, 9], ![0, 13, 1, 4, 11, 5, 6], ![0, 13, 1, 4, 11, 12, 6], ![0, 13, 1, 4, 7, 12, 6], ![0, 13, 14, 15, 5, 6, 9], ![0, 13, 14, 1, 5, 6, 9], ![0, 13, 14, 1, 11, 5, 6], ![0, 13, 14, 1, 11, 12, 6]], [
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨37, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨52416, 0⟩⟩, [0, 6, 10, 13, 18], [1, 7, 11, 14, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 69⟩, ⟨0, 69⟩, ⟨0, 14⟩, ⟨0, 78⟩, ⟨0, 88⟩], ⟨0, 162160⟩⟩, [0, 1, 3, 6, 7, 8], [2, 4, 5, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 111⟩, ⟨0, 111⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12], [6, 7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨69, 0⟩, ⟨69, 0⟩, ⟨14, 0⟩, ⟨83, 0⟩, ⟨83, 0⟩], ⟨162160, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩, ⟨56, 0⟩, ⟨120, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 69⟩, ⟨0, 14⟩, ⟨0, 78⟩, ⟨0, 88⟩], ⟨0, 162160⟩⟩, [6, 7, 13, 14], [8, 15]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 74⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 104832⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨23, 0⟩, ⟨69, 0⟩, ⟨14, 0⟩, ⟨83, 0⟩, ⟨83, 0⟩], ⟨162160, 0⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 14⟩, ⟨0, 83⟩, ⟨0, 83⟩], ⟨0, 162160⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨74, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨104832, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 6, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 7, 3, 3, 3, 8, 8, 8, 8], [7, 3, 3, 3, 8, 8, 8, 8], [3, 3, 3, 8, 8, 8, 8], [0, 6, 8, 8, 8, 8], [6, 8, 8, 8, 8], [8, 8, 8, 8], [9, 9, 9], [10, 10], [0], []],
    [VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk075 massD7Chunk075_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk076 massD7Chunk076_checked ⟨5, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686928247944965642880179202098878498993362975414251808837536578942426979628194561773273088⟩

end Goldbach.DS6.Finite
