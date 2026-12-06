import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk116Packet : ChamberPacket 6 :=
  ⟨⟨⟨![15001, 15705, 16151, 16472, 16797, 16852, 18222], 32⟩, [⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 1, 7, 8, 9, 4, 6], ![0, 1, 7, 8, 3, 4, 6], ![0, 11, 7, 3, 4, 5, 6], ![0, 11, 7, 8, 9, 10, 6], ![0, 11, 7, 8, 9, 4, 6], ![0, 11, 7, 8, 3, 4, 6], ![0, 11, 12, 7, 4, 5, 6], ![0, 11, 12, 7, 9, 10, 6], ![0, 11, 12, 7, 9, 4, 6], ![0, 11, 12, 13, 7, 5, 6], ![0, 11, 12, 13, 7, 10, 6], ![0, 11, 12, 13, 14, 10, 6]], [
      ⟨⟨![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 49568⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 24784⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨70, 0⟩, ⟨70, 0⟩], ⟨217424, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 14⟩], ⟨0, 28448⟩⟩, [2, 6, 10], [3, 7, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 5⟩, ⟨0, 70⟩], ⟨0, 85344⟩⟩, [2, 3, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [5, 9], [6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 37⟩, ⟨0, 83⟩, ⟨0, 18⟩], ⟨0, 181648⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 37⟩, ⟨0, 55⟩, ⟨0, 46⟩], ⟨0, 181648⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩], ⟨28448, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨33, 0⟩, ⟨42, 0⟩], ⟨85344, 0⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 4, 6, 6, 6, 6, 6, 6], [4, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [5, 5, 7, 7, 7], [3, 7, 7, 7], [7, 7, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨18, by decide⟩],
    2826771855454557901022351665976301984820029451586679973569642818775574910299324550374171496649998177670840247214200656578385603985833415330721184220363609899257561088000⟩

end Goldbach.DS6.Finite
