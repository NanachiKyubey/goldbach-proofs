import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk026Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13741, 14401, 14671, 14992, 15141, 15240, 16214], 29⟩, [⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![508, 508, 508, 508, 508, 508, 552], 1⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 4, 5, 6], ![0, 1, 2, 7, 8, 4, 6], ![0, 1, 2, 7, 8, 9, 6], ![0, 1, 10, 7, 4, 5, 6], ![0, 1, 10, 7, 8, 4, 6], ![0, 1, 10, 7, 8, 9, 6], ![0, 1, 10, 11, 8, 4, 6], ![0, 1, 10, 11, 8, 9, 6], ![0, 1, 10, 11, 12, 9, 6], ![0, 13, 14, 11, 8, 4, 6], ![0, 13, 14, 11, 8, 9, 6], ![0, 13, 14, 11, 12, 9, 6], ![0, 13, 14, 15, 12, 9, 6], ![0, 13, 10, 7, 4, 5, 6], ![0, 13, 10, 7, 8, 4, 6], ![0, 13, 10, 7, 8, 9, 6], ![0, 13, 10, 11, 8, 4, 6], ![0, 13, 10, 11, 8, 9, 6], ![0, 13, 10, 11, 12, 9, 6]], [
      ⟨⟨![⟨46, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨37, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨181648, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨37, 0⟩, ⟨83, 0⟩, ⟨18, 0⟩], ⟨181648, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨24784, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 33⟩, ⟨0, 42⟩], ⟨0, 85344⟩⟩, [1, 4, 14], [2, 3, 5, 6, 15, 16]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 14⟩], ⟨0, 28448⟩⟩, [2, 5, 7, 10, 15, 17], [3, 6, 8, 11, 16, 18]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 5⟩, ⟨0, 70⟩], ⟨0, 85344⟩⟩, [4, 5, 6, 14, 15, 16], [7, 8, 9, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 5⟩, ⟨0, 70⟩], ⟨0, 85344⟩⟩, [7, 8, 10, 11, 17, 18], [9, 12, 19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 116⟩, ⟨0, 70⟩, ⟨0, 70⟩], ⟨0, 217424⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨44, 0⟩, ⟨21, 0⟩, ⟨58, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108712, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 6, 7, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [3, 3, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [4, 6], [6], []],
    [VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk009 massD7Chunk009_checked ⟨21, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226876476690292616858678842276601528842962848296970539615198926897941686969826420288189890560⟩

end Goldbach.DS6.Finite
