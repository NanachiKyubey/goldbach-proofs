import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk015Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10392, 10606, 10971, 11140, 11714, 20777], 21⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 6, 7], ![0, 1, 8, 4, 5, 6], ![0, 1, 8, 4, 6, 7], ![0, 1, 8, 9, 4, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 4, 5, 6], ![0, 10, 2, 4, 6, 7], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 4, 7], ![0, 10, 11, 12, 2, 3], ![0, 10, 13, 3, 4, 5], ![0, 10, 13, 14, 3, 5], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 3], ![0, 15, 8, 4, 5, 6], ![0, 15, 8, 4, 6, 7], ![0, 15, 8, 9, 4, 7], ![0, 15, 11, 9, 4, 7], ![0, 15, 10, 4, 5, 6], ![0, 15, 10, 4, 6, 7], ![0, 15, 10, 11, 4, 7], ![0, 15, 10, 13, 14, 5], ![0, 15, 10, 13, 4, 5], ![0, 15, 10, 13, 11, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨7, 0⟩], ⟨0, 25088⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩], ⟨12452, 0⟩⟩, [1, 3, 7, 16, 20], [2, 4, 8, 17, 21]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [3, 4, 16, 17], [5, 18]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2032⟩⟩, [6, 7, 8, 20, 21], [9, 10, 11, 22]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 87808⟩⟩, [6, 7, 8], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨47040, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨124992, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 19⟩, ⟨0, 65⟩, ⟨0, 28⟩], ⟨0, 87808⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨7, 0⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨6312, 0⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 22136⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨44, 0⟩], ⟨15760, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 21⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 90944⟩⟩, [16, 17, 18], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 62496⟩⟩, [19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 181888⟩⟩, [20, 21], [23, 24, 25]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 124992⟩⟩, [22], [23, 24, 25]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨124992, 0⟩⟩, [23], [25]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨22, 0⟩], ⟨26676, 0⟩⟩, [24], [25]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 5, 17, 18, 18, 18, 18, 18, 18], [5, 17, 18, 18, 18, 18, 18, 18], [17, 18, 18, 18, 18, 18, 18], [19, 19, 19, 19, 19, 19], [4, 7, 20, 20, 20], [7, 20, 20, 20], [21, 21, 21], [22, 23], [24], []],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨37, by decide⟩],
    95361243009696693341976569776689815336063843940221155319393419643709086808964403864535040⟩

end Goldbach.DS6.Finite
