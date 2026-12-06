import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk132Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13177, 13665, 13986, 14444, 14714, 14856, 15958], 28⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 8, 9, 7, 6], ![0, 1, 10, 2, 4, 5, 6], ![0, 1, 10, 2, 4, 7, 6], ![0, 1, 10, 2, 9, 7, 6], ![0, 1, 10, 11, 4, 5, 6], ![0, 1, 10, 11, 4, 7, 6], ![0, 1, 10, 11, 12, 4, 7], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 7, 6], ![0, 13, 2, 8, 9, 7, 6], ![0, 13, 14, 8, 9, 7, 6]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 34944⟩⟩, [0, 4, 10], [1, 5, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 94672⟩⟩, [0, 1, 4, 5, 10, 11], [2, 6, 12]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 44⟩], ⟨0, 86160⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨47336, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨18, 0⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10160⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 14⟩, ⟨2, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 5080⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 151568⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩], ⟨115424, 0⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 1, 5, 5, 5, 4, 4, 4, 4, 4], [1, 5, 5, 5, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [0, 1, 8, 9], [1, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD7Chunk063 massD7Chunk063_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨13, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578364650510014626160834531854294064201896900184704436569773863270083564763764193393368622956544⟩

end Goldbach.DS6.Finite
