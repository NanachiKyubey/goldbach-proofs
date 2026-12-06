import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk139Packet : ChamberPacket 6 :=
  ⟨⟨⟨![14661, 14968, 15612, 15694, 16482, 16555, 17628], 31⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1058, 1076, 1132], 2⟩, ⟨![965, 965, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![2408, 2408, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 7, 6], ![0, 1, 2, 8, 7, 9, 6], ![0, 1, 10, 2, 4, 5, 6], ![0, 1, 10, 2, 4, 7, 6], ![0, 1, 10, 2, 7, 9, 6], ![0, 1, 10, 11, 12, 5, 6], ![0, 1, 10, 11, 4, 5, 6], ![0, 1, 10, 11, 4, 7, 6], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 4, 7, 6], ![0, 13, 2, 3, 8, 7, 6], ![0, 13, 2, 8, 7, 9, 6], ![0, 13, 14, 8, 7, 9, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨19, 0⟩, ⟨0, 37⟩], ⟨0, 36576⟩⟩, [0, 4, 8, 10], [1, 5, 9, 11]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [0, 1, 4, 5, 10, 11], [2, 6, 12]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 97⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨176352, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨19, 0⟩, ⟨0, 37⟩], ⟨0, 36576⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 74⟩, ⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 1, 5, 5, 5, 4, 4, 4, 4, 4], [1, 5, 5, 5, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4], [6, 6, 4, 4, 4, 4, 4], [0, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [0, 1, 7, 8], [1, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk071 massD7Chunk071_checked ⟨22, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351169214758842377748396426309777326487617434683477360331934430765343512906909529680134537216⟩

end Goldbach.DS6.Finite
