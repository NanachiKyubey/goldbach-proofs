import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk028Packet : ChamberPacket 6 :=
  ⟨⟨⟨![10337, 11035, 11221, 11314, 11435, 11564, 12294], 22⟩, [⟨![464, 514, 514, 514, 514, 514, 566], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![1392, 1503, 1503, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![1392, 1438, 1568, 1568, 1568, 1568, 1698], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![508, 508, 508, 508, 508, 508, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 538, 566], 1⟩, ⟨![494, 508, 508, 508, 508, 508, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 9, 10, 7, 5], ![0, 1, 2, 9, 3, 7, 5], ![0, 1, 2, 9, 3, 4, 5], ![0, 1, 11, 2, 10, 7, 5], ![0, 1, 11, 2, 7, 8, 6], ![0, 1, 11, 2, 7, 5, 6], ![0, 1, 11, 12, 2, 8, 6], ![0, 13, 11, 2, 10, 7, 5], ![0, 13, 11, 2, 7, 8, 6], ![0, 13, 11, 2, 7, 5, 6], ![0, 13, 11, 12, 2, 8, 6], ![0, 13, 14, 12, 2, 8, 6]], [
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨28, 0⟩], ⟨12992, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨12992, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 25⟩, ⟨0, 12⟩], ⟨0, 50800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨46, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [1, 7, 11], [2, 8, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 46⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12992, 0⟩⟩, [6, 10], [7, 8, 11, 12]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨12992, 0⟩⟩, [6, 7, 8, 10, 11, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 125⟩, ⟨0, 97⟩, ⟨0, 88⟩], ⟨0, 254000⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3], [7, 7, 8, 3, 3, 3, 3, 3], [4, 8, 3, 3, 3, 3, 3], [8, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [7, 7, 8, 9], [4, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk011 massD7Chunk011_checked ⟨14, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525226876476811709422622786801369281229416873601294060618977434952427602272416218013699074424832⟩

end Goldbach.DS6.Finite
