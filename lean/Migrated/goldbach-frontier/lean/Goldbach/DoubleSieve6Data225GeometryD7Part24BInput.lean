import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk117Packet : ChamberPacket 6 :=
  ⟨⟨⟨![14946, 15650, 16096, 16527, 16852, 16907, 18222], 32⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 8, 9, 6], ![0, 1, 2, 7, 8, 4, 6], ![0, 1, 2, 7, 3, 4, 6], ![0, 1, 10, 11, 2, 5, 6], ![0, 1, 10, 11, 2, 9, 6], ![0, 1, 10, 11, 12, 9, 6], ![0, 1, 10, 2, 4, 5, 6], ![0, 1, 10, 2, 8, 9, 6], ![0, 1, 10, 2, 8, 4, 6], ![0, 13, 14, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 7, 8, 9, 6], ![0, 13, 2, 7, 8, 4, 6], ![0, 13, 2, 7, 3, 4, 6]], [
      ⟨⟨![⟨88, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨266992, 0⟩⟩, [0, 7], [1, 2, 3, 8, 9]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 79⟩, ⟨0, 125⟩, ⟨0, 60⟩], ⟨0, 247504⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [1, 8, 12], [2, 9, 13]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 19488⟩⟩, [1, 2, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨6496, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨19488, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨79, 0⟩, ⟨97, 0⟩, ⟨88, 0⟩], ⟨247504, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 60⟩, ⟨0, 60⟩], ⟨0, 115424⟩⟩, [10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨74, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨151568, 0⟩⟩, [11], [12, 13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [5, 6, 7, 7, 7, 2, 2, 2, 2, 2], [6, 7, 7, 7, 2, 2, 2, 2, 2], [7, 7, 7, 2, 2, 2, 2, 2], [0, 0, 2, 2, 2, 2, 2], [3, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2], [8, 8, 8, 8], [9, 9, 9], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk058 massD7Chunk058_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨8, by decide⟩],
    2826771855454557901022351665976301984820029451586679973569642818775574910299324550366400821081095261388847396253603495938982665072563584162816256107816778538505702735872⟩

end Goldbach.DS6.Finite
