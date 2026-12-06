import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk083 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5765, 6385, 6582, 6750, 8746, 8972], 12⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 6, 2, 5], ![0, 9, 1, 6, 5, 8], ![0, 9, 10, 1, 2, 3], ![0, 9, 10, 1, 6, 2], ![0, 9, 10, 11, 1, 3]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [0, 4, 7], [1, 2, 3, 5, 6, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨19, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 41440⟩⟩, [1, 5], [2, 3, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨5376, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨72352, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨21, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨15752, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [0, 0, 4, 4, 4], [2, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk041 massD6Chunk041_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨3, by decide⟩],
    95361242991177196069583310655006035763429763287661640818484858056526693583654490361298944⟩]

theorem geometryD6Chunk083_checked :
    geometryD6Chunk083.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk084 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5853, 6311, 6540, 6764, 8637, 9095], 12⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 10, 2, 3, 5], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 6, 2, 5], ![0, 9, 1, 6, 5, 8], ![0, 11, 2, 3, 4, 5], ![0, 11, 10, 2, 3, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 8], [4, 5, 6, 7, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2, 3], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨9, 0⟩], ⟨25160, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 46⟩, ⟨0, 9⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 61224⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨63352, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨61264, 0⟩⟩, [4, 5, 6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩, ⟨23, 0⟩], ⟨113160, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨72312, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2], [4, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 2, 2], [5, 5, 5, 6, 6], [7, 7, 6, 6], [8, 6, 6], [6, 6], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨13, by decide⟩],
    95361242991177196069583310655006035763432686290936302624321265387506499922025668635787264⟩,
  ⟨⟨⟨![4029, 4085, 4346, 4514, 5885, 5941], 8⟩, [⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1568, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2032, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨16, by decide⟩],
    95361242991177196069583310655006035763432685577312456271341483314688543725953287532314624⟩]

theorem geometryD6Chunk084_checked :
    geometryD6Chunk084.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk085 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6398, 6754, 7148, 7316, 9133, 10051], 13⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 2, 7, 8], ![0, 1, 6, 2, 3, 8], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 6, 3, 4], ![0, 9, 1, 6, 3, 8], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 6, 3, 8], ![0, 9, 10, 11, 3, 8], ![0, 9, 12, 1, 6, 8], ![0, 9, 12, 10, 6, 8], ![0, 9, 12, 10, 11, 8], ![0, 9, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 21360⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 86464⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 696⟩⟩, [0, 1, 2, 3], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨28448, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 86464⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1495⟩, ⟨0, 3315⟩, ⟨0, 1036⟩, ⟨0, 4351⟩, ⟨0, 1036⟩], ⟨0, 6218240⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 117376⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 459⟩, ⟨0, 2279⟩, ⟨0, 0⟩, ⟨0, 1887⟩, ⟨0, 1036⟩], ⟨0, 3199168⟩⟩, [4, 5, 6], [10, 11, 12]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨66976, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 1495⟩, ⟨0, 3315⟩, ⟨0, 1036⟩, ⟨0, 1887⟩, ⟨0, 1036⟩], ⟨0, 4823616⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 17168⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 67568⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨40848, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 116⟩, ⟨0, 28⟩], ⟨0, 158224⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 108416⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [5, 5, 6, 6, 6, 7, 7, 7, 8], [9, 6, 6, 6, 7, 7, 7, 8], [6, 6, 6, 7, 7, 7, 8], [10, 11, 12, 12, 12, 8], [11, 12, 12, 12, 8], [12, 12, 12, 8], [13, 13, 8], [14, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨30, by decide⟩],
    95361242991177196069583310655006035763432686335537793021379976369377480008519398241337344⟩]

theorem geometryD6Chunk085_checked :
    geometryD6Chunk085.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
