import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk159 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4788, 4936, 5158, 5808, 6643, 8667], 10⟩, [⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 464, 464, 640, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 130⟩, ⟨0, 130⟩, ⟨0, 37⟩], ⟨0, 212424⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨28, 0⟩, ⟨0, 130⟩, ⟨0, 102⟩, ⟨0, 37⟩], ⟨0, 168520⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨37, 0⟩], ⟨25000, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk078 massD6Chunk078_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk078 massD6Chunk078_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk078 massD6Chunk078_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk078 massD6Chunk078_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨0, by decide⟩],
    95361238248333220909111946221238028994223280504794716336520664080769848942196346102743040⟩,
  ⟨⟨⟨![9228, 10071, 10103, 10818, 14058, 14122], 19⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 19⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 36288⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 19⟩, ⟨0, 28⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 86096⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 56⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 86096⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 14⟩, ⟨0, 28⟩], ⟨0, 14336⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨5, by decide⟩],
    95361238248333220909111946118393994161644979822058765652576655820521676569795042991931392⟩]

theorem geometryD6Chunk159_checked :
    geometryD6Chunk159.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk160 : List (ChamberPacket 5) := [
  ⟨⟨⟨![14345, 15188, 15280, 16598, 21073, 21916], 29⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![1392, 1568, 1568, 1744, 2264, 2264], 3⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 12, 3], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 2, 3], ![0, 13, 10, 11, 12, 3], ![0, 13, 14, 1, 2, 3], ![0, 13, 14, 1, 6, 3], ![0, 13, 14, 11, 2, 3], ![0, 13, 14, 11, 12, 3], ![0, 13, 14, 15, 6, 3], ![0, 13, 14, 15, 12, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨18, 0⟩, ⟨9, 0⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 19496⟩⟩, [0, 8], [1, 2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 18], [4, 5, 6, 7, 11, 12, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 19⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 19496⟩⟩, [1, 9], [2, 3, 10]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 52264⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 63352⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨61264, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨8408, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 41400⟩⟩, [6, 12, 16], [7, 13, 17]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨55560, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨14, 0⟩], ⟨133024, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨36064, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨5752, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨83216, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 1, 1, 1, 9, 9, 9, 9, 9, 9], [3, 1, 1, 1, 9, 9, 9, 9, 9, 9], [1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [11, 1, 1, 12, 12], [1, 1, 12, 12], [8, 13, 13], [13, 13], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk079 massD6Chunk079_checked ⟨25, by decide⟩],
    95361238248333220909111946118393994161647902825333427458413063151501482908166221266419712⟩]

theorem geometryD6Chunk160_checked :
    geometryD6Chunk160.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
