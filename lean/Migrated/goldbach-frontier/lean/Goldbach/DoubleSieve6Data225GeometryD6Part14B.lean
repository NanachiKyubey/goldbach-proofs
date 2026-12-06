import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk069 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10965, 11544, 11680, 12294, 16069, 16648], 22⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 1, 6, 4, 9, 8], ![0, 1, 6, 4, 5, 8], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 7, 5, 8], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 7, 5], ![0, 10, 11, 12, 2, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 12, 2, 7], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 7, 5], ![0, 13, 11, 12, 2, 7]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 35696⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 19⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨30312, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 102072⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨23, 0⟩], ⟨113160, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨23, 0⟩], ⟨113160, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 63352⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨61264, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [9, 12, 17], [10, 13, 14, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨8408, 0⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨55560, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 19⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 19496⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 14⟩], ⟨0, 133024⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 10, 10, 10, 10, 10, 10, 10, 10], [12, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 13, 13, 2, 2, 2], [14, 13, 13, 2, 2, 2], [13, 13, 2, 2, 2], [2, 15, 15, 15], [15, 15, 15], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨21, by decide⟩],
    95361242991177196069583310667861540117504608495271999363050566207684123872288011318198272⟩]

theorem geometryD6Chunk069_checked :
    geometryD6Chunk069.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk070 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12175, 12426, 12622, 13440, 17743, 17994], 24⟩, [⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 3, 7, 8, 9], ![0, 1, 3, 7, 10, 9], ![0, 1, 3, 10, 6, 5], ![0, 1, 3, 10, 9, 5], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 9, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 12, 2, 4, 5], ![0, 13, 12, 2, 4, 5], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 4, 8, 9], ![0, 13, 1, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1568, 0⟩⟩, [0, 2, 8], [1, 3, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨21, 0⟩, ⟨0, 23⟩], ⟨0, 16496⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨11040, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨0, 25024⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨19, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 47104⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1568⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨32992, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨0, 30⟩, ⟨0, 37⟩], ⟨0, 55624⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 30720⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨74, 0⟩], ⟨61440, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [4, 4, 5, 5, 2, 2, 2, 3, 3, 3, 3], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3], [7, 7, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 3, 9, 9, 9, 9], [3, 9, 9, 9, 9], [9, 9, 9, 9], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨36, by decide⟩],
    95361242991177196069583310667861540117504607781648153010070784134866167676215630214725632⟩]

theorem geometryD6Chunk070_checked :
    geometryD6Chunk070.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
