import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk121 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10513, 10651, 11054, 11430, 12061, 19891], 21⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 9, 2, 3, 5], ![0, 1, 9, 2, 7, 5], ![0, 1, 9, 10, 3, 5], ![0, 11, 1, 2, 3, 6], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 4], ![0, 11, 2, 7, 4, 5], ![0, 11, 12, 7, 4, 5]], [
      ⟨⟨![⟨647, 0⟩, ⟨0, 1817⟩, ⟨2464, 0⟩, ⟨2671, 0⟩, ⟨0, 0⟩], ⟨2160080, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 647⟩, ⟨1817, 0⟩, ⟨0, 1820⟩, ⟨0, 2671⟩, ⟨644, 0⟩], ⟨0, 1449104⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 325⟩, ⟨1495, 0⟩, ⟨0, 1820⟩, ⟨0, 2671⟩, ⟨644, 0⟩], ⟨0, 1449104⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 20858⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56922, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 16800⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨4058, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 16800⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨16800, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 20858⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2134⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨88, 0⟩], ⟨63920, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 60⟩], ⟨0, 33008⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 60⟩], ⟨0, 33008⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5], [6, 6, 7, 7, 7, 4, 5, 5, 5, 5], [8, 7, 7, 7, 4, 5, 5, 5, 5], [7, 7, 7, 4, 5, 5, 5, 5], [9, 10, 4, 5, 5, 5, 5], [10, 4, 5, 5, 5, 5], [4, 5, 5, 5, 5], [11, 11, 11, 11], [12, 13, 14], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨40, by decide⟩],
    95361242991169959064005978508491614792722195893801444089547441916731032190855529992552448⟩,
  ⟨⟨⟨![8165, 8285, 8345, 8758, 9139, 14908], 16⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩], ⟨0, 25008⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 28⟩], ⟨0, 61798⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 56⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 28⟩], ⟨0, 61798⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨0, 28⟩], ⟨0, 61798⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk057 massD6Chunk057_checked ⟨45, by decide⟩],
    95361242991169959064005978405647579960146818259115870179713035355310040588757888044892160⟩]

theorem geometryD6Chunk121_checked :
    geometryD6Chunk121.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk122 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10514, 10889, 11101, 11894, 12775, 22027], 22⟩, [⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 464, 566, 640, 1002], 1⟩, ⟨![1466, 1466, 1466, 1698, 1772, 2932], 3⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![2496, 2496, 2496, 2672, 2848, 4992], 5⟩, ⟨![464, 464, 464, 464, 640, 1104], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 4, 5, 8], ![0, 6, 7, 4, 9, 8], ![0, 6, 7, 3, 5, 8], ![0, 6, 7, 3, 8, 10], ![0, 6, 7, 3, 4, 5], ![0, 6, 1, 3, 4, 5], ![0, 6, 1, 4, 5, 8], ![0, 6, 1, 4, 9, 8], ![0, 6, 1, 11, 9, 8], ![0, 12, 7, 4, 5, 8], ![0, 12, 7, 4, 9, 8], ![0, 12, 7, 3, 5, 8], ![0, 12, 7, 3, 8, 10], ![0, 12, 7, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 5, 8], ![0, 12, 2, 3, 8, 10], ![0, 12, 2, 8, 10, 13]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨30886, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2134⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 459⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3256⟩, ⟨1232, 0⟩], ⟨0, 1267392⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [1, 2, 10, 11], [3, 4, 12, 13]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 1010⟩⟩, [1, 2, 10, 11], [5, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [1, 2, 3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [3, 12, 16], [4, 13, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [3, 4, 12, 13], [5, 14]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨30886, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨647, 0⟩, ⟨1232, 0⟩, ⟨1232, 0⟩, ⟨0, 2024⟩, ⟨2464, 0⟩], ⟨1874880, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1820, 0⟩, ⟨2405, 0⟩, ⟨2405, 0⟩, ⟨0, 851⟩, ⟨2464, 0⟩], ⟨4258416, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 1010⟩⟩, [10, 11, 12, 13, 14], [15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [10, 11, 12, 13, 14], [16, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 102⟩⟩, [15], [16, 17, 18]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [16, 17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 3, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 3, 3, 4, 13, 14, 14, 14], [3, 3, 4, 13, 14, 14, 14], [8, 9, 13, 14, 14, 14], [9, 13, 14, 14, 14], [13, 14, 14, 14], [15, 15, 15], [8, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨18, by decide⟩],
    95361242991169959064005978508918850053625730784108708705778721839480773386482192232742912⟩]

theorem geometryD6Chunk122_checked :
    geometryD6Chunk122.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk123 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11160, 11243, 11409, 12534, 13258, 23196], 23⟩, [⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 464, 566, 640, 1002], 1⟩, ⟨![1466, 1466, 1466, 1698, 1772, 2932], 3⟩, ⟨![2496, 2496, 2496, 2672, 2848, 4992], 5⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 464, 464, 640, 1104], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 6, 7, 8], ![0, 1, 9, 6, 7, 8], ![0, 10, 11, 4, 12, 6], ![0, 10, 11, 4, 5, 6], ![0, 10, 11, 3, 5, 6], ![0, 10, 11, 3, 6, 7], ![0, 10, 11, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 3, 6, 7], ![0, 10, 2, 6, 7, 8], ![0, 10, 2, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1466, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨44914, 0⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [1, 7, 10], [2, 8, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [1, 2, 10, 11], [3, 12]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨0, 9328⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨459, 0⟩, ⟨459, 0⟩, ⟨459, 0⟩, ⟨3256, 0⟩, ⟨0, 773⟩], ⟨1987104, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨0, 44914⟩⟩, [5, 6], [9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨0, 44914⟩⟩, [5, 6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1466⟩⟩, [7, 8, 10, 11, 12], [9, 13]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 9, 9, 9, 10], [7, 7, 8, 9, 9, 9, 10], [2, 11, 9, 9, 9, 10], [11, 9, 9, 9, 10], [9, 9, 9, 10], [2, 3, 11], [3, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk058 massD6Chunk058_checked ⟨32, by decide⟩],
    95361242991169959064005978508918850053631576790658032317451536559468825404726749167616000⟩]

theorem geometryD6Chunk123_checked :
    geometryD6Chunk123.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
