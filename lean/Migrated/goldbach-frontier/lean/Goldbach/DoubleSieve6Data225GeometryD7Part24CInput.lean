import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk118Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13541, 14327, 14689, 14870, 15167, 15252, 16554], 29⟩, [⟨![464, 514, 514, 514, 514, 514, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 508, 508, 508, 508, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 508, 596], 1⟩, ⟨![494, 508, 508, 508, 508, 508, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 9, 3, 7, 5], ![0, 1, 2, 9, 3, 4, 5], ![0, 1, 2, 9, 10, 7, 5], ![0, 1, 3, 4, 5, 11, 6], ![0, 1, 3, 7, 12, 8, 6], ![0, 1, 3, 7, 12, 11, 6], ![0, 1, 3, 7, 5, 11, 6], ![0, 13, 1, 2, 7, 8, 6], ![0, 13, 1, 2, 7, 5, 6], ![0, 13, 1, 2, 10, 7, 5], ![0, 13, 1, 7, 12, 8, 6], ![0, 13, 1, 7, 12, 11, 6], ![0, 13, 1, 7, 5, 11, 6], ![0, 13, 14, 15, 2, 8, 6], ![0, 13, 14, 1, 2, 8, 6], ![0, 13, 14, 1, 12, 8, 6], ![0, 13, 14, 1, 12, 11, 6]], [
      ⟨⟨![⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 134⟩, ⟨0, 116⟩, ⟨0, 60⟩], ⟨0, 254000⟩⟩, [0, 6], [1, 2, 7, 8, 9]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨254000, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 12]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12], [6, 7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 25⟩, ⟨0, 12⟩], ⟨0, 50800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨134, 0⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨254000, 0⟩⟩, [1, 7, 8, 10, 13, 14], [2, 9, 11, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [7, 13, 18], [8, 14, 19]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 125⟩, ⟨0, 97⟩, ⟨0, 88⟩], ⟨0, 254000⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 46⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 8, 8, 8, 8], [1, 2, 2, 2, 8, 8, 8, 8], [2, 2, 2, 8, 8, 8, 8], [7, 4, 8, 8, 8, 8], [4, 8, 8, 8, 8], [8, 8, 8, 8], [9, 9, 9], [10, 10], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk059 massD7Chunk059_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk060 massD7Chunk060_checked ⟨5, by decide⟩],
    2826771855454557901022351665976301984820029451586679973569642818775574910299324550374292913455762285629932926914774567331382694065195651356250844805810001492668445622272⟩

end Goldbach.DS6.Finite
