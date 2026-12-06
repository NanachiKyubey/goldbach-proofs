import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part05
import Goldbach.DoubleSieve6Data225MassD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk082Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8588, 9060, 9936, 10104, 11822, 15290], 18⟩, [⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 566, 566, 668, 872], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 9, 7, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 3, 4], ![0, 10, 2, 6, 7, 4], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 6, 3, 4], ![0, 10, 14, 6, 7, 4], ![0, 10, 14, 15, 7, 4], ![0, 10, 14, 15, 12, 4], ![0, 10, 14, 11, 3, 4], ![0, 10, 14, 11, 12, 4], ![0, 16, 8, 2, 4, 5], ![0, 16, 8, 2, 7, 4], ![0, 16, 8, 9, 7, 4], ![0, 16, 17, 9, 7, 4], ![0, 16, 17, 15, 7, 4], ![0, 16, 17, 15, 12, 4], ![0, 16, 10, 2, 4, 5], ![0, 16, 10, 2, 7, 4], ![0, 16, 10, 12, 4, 5], ![0, 16, 10, 12, 13, 5], ![0, 16, 10, 15, 7, 4], ![0, 16, 10, 15, 12, 4]], [
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 6, 9, 10, 11], [1, 2, 7, 8, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 15700⟩⟩, [1, 3, 7, 12, 18, 24, 26, 27], [2, 4, 8, 13, 19, 25, 28, 29]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 31400⟩⟩, [3, 4, 18, 19], [5, 20]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 97⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨266, 0⟩, ⟨0, 1302⟩, ⟨0, 3441⟩, ⟨0, 3959⟩, ⟨0, 1036⟩], ⟨0, 5332144⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨266, 0⟩, ⟨0, 1302⟩, ⟨0, 3441⟩, ⟨3441, 0⟩, ⟨0, 1036⟩], ⟨0, 1143744⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [12, 13, 18, 19, 20, 24, 25], [14, 15, 21, 22, 23, 28, 29]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 544⟩⟩, [14, 22, 28], [15, 23, 29]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨15700, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 50⟩, ⟨0, 7⟩], ⟨0, 36028⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨18152, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 544⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨31400, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨18152, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨392, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2046, 0⟩, ⟨0, 259⟩], ⟨1174164, 0⟩⟩, [26], [27]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 6, 6, 6, 7, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 6, 6, 7, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 8, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [9, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 10, 10, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 10, 11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 5, 10, 10, 10, 15, 15, 15, 15, 15, 15], [5, 10, 10, 10, 15, 15, 15, 15, 15, 15], [10, 10, 10, 15, 15, 15, 15, 15, 15], [16, 16, 17, 17, 17, 17, 17, 17], [12, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [4, 18, 18, 10, 10], [18, 18, 10, 10], [19, 4, 4], [4, 4], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨15, by decide⟩],
    95361242991177196069583310757850070596008063970397591502428866316774865956055793472110592⟩

end Goldbach.DS6.Finite
