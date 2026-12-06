import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk106 : List (ChamberPacket 5) := [
  ⟨⟨⟨![15208, 15598, 16139, 16440, 17674, 30541], 31⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![2496, 2496, 2496, 2672, 2848, 4992], 5⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![1480, 1480, 1568, 1568, 1744, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 9], ![0, 1, 7, 2, 3, 5], ![0, 1, 7, 8, 2, 5], ![0, 1, 7, 8, 9, 2], ![0, 10, 2, 3, 4, 5], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 3, 5], ![0, 10, 11, 12, 13, 5], ![0, 14, 1, 3, 4, 5], ![0, 14, 1, 7, 3, 5], ![0, 14, 1, 7, 8, 5], ![0, 14, 1, 6, 7, 8], ![0, 14, 11, 3, 4, 5], ![0, 14, 11, 12, 3, 5], ![0, 14, 11, 12, 13, 5], ![0, 14, 15, 7, 3, 5], ![0, 14, 15, 7, 8, 5], ![0, 14, 15, 12, 3, 5], ![0, 14, 15, 12, 13, 5], ![0, 14, 15, 8, 13, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 87808⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2032⟩⟩, [0, 9], [2, 3, 4, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3136, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨47040, 0⟩⟩, [0, 1, 2, 3, 4], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 68096⟩⟩, [2, 10], [3, 4, 11]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 124992⟩⟩, [3, 10, 11], [4, 12]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨7, 0⟩], ⟨0, 25088⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [6, 13], [7, 8, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7, 14, 18], [8, 15, 19]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 181888⟩⟩, [9], [12]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨21, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨44, 0⟩], ⟨90944, 0⟩⟩, [9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨44, 0⟩], ⟨62496, 0⟩⟩, [9, 10, 11, 12], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨44, 0⟩], ⟨15760, 0⟩⟩, [13, 14, 15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨5, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨56896, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2032, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨37592, 0⟩⟩, [16, 17], [20]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨0, 9144⟩⟩, [18, 19], [20]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 11, 12, 12, 12, 13, 13, 13, 13, 13], [5, 6, 12, 12, 12, 13, 13, 13, 13, 13], [6, 12, 12, 12, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13], [9, 9, 14, 14, 14, 14, 14], [10, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [15, 16, 16, 17], [16, 16, 17], [10, 18], [18], []],
    [VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk051 massD6Chunk051_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨7, by decide⟩],
    95361242991169959064005978508918457734673778683697957772890929397395873367698303122145280⟩]

theorem geometryD6Chunk106_checked :
    geometryD6Chunk106.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk107 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5484, 5502, 5882, 5891, 6244, 10597], 11⟩, [⟨![501, 501, 538, 538, 566, 956], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨8, by decide⟩],
    95361242991169959064005978508491614816667484391757124092112808081100913202259823379349504⟩,
  ⟨⟨⟨![12415, 12887, 13184, 13239, 14260, 24015], 25⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 3, 9, 4], ![0, 10, 8, 2, 3, 4], ![0, 10, 8, 2, 7, 4], ![0, 10, 8, 3, 9, 4], ![0, 10, 11, 3, 9, 4]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 88⟩], ⟨0, 107824⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨107824, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨107824, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨71760, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [4, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk052 massD6Chunk052_checked ⟨18, by decide⟩],
    95361242991169959064005978508893349303786989134613101203348926432512605322864117472559104⟩]

theorem geometryD6Chunk107_checked :
    geometryD6Chunk107.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
