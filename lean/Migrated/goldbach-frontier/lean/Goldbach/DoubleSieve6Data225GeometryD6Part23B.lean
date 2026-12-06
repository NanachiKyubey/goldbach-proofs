import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk114 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5289, 5326, 5363, 5511, 6300, 11811], 11⟩, [⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![464, 464, 464, 464, 640, 1104], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨17, by decide⟩],
    95361242991169959064005978508918850053631715323235654733083666095576022188456033799634944⟩,
  ⟨⟨⟨![5628, 6133, 6253, 6550, 6875, 11761], 12⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 8, 9], ![0, 6, 7, 2, 5, 9], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 34970⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨8934, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨4058, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 8934⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨22, by decide⟩],
    95361242991169959064005978508893349327825722393505625811246940694665357860223032871616512⟩]

theorem geometryD6Chunk114_checked :
    geometryD6Chunk114.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk115 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10147, 10513, 10651, 11430, 12061, 20798], 21⟩, [⟨![1466, 1466, 1466, 1698, 1772, 2932], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![2496, 2496, 2496, 2672, 2848, 4992], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 2, 5, 7], ![0, 1, 6, 2, 8, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 6, 5, 7], ![0, 9, 10, 11, 1, 3], ![0, 9, 10, 1, 3, 4], ![0, 9, 10, 1, 6, 4], ![0, 12, 1, 6, 8, 7], ![0, 12, 9, 1, 6, 7], ![0, 12, 9, 10, 11, 1], ![0, 12, 9, 10, 1, 6]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨30886, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2134⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 116⟩, ⟨0, 37⟩], ⟨0, 164720⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨30886, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨28, 0⟩], ⟨0, 26010⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [4, 8, 12], [5, 6, 9, 13]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 76102⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨3866, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩], ⟨76102, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 51⟩], ⟨0, 23072⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [11], [12, 13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [9, 9, 7, 7, 7, 7], [5, 7, 7, 7, 7], [7, 7, 7, 7], [10, 10, 10], [11, 11], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk054 massD6Chunk054_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨7, by decide⟩],
    95361242991169959064005978508918457734767269116560968968939771360329767277497289382297600⟩,
  ⟨⟨⟨![8840, 8886, 8978, 9918, 10280, 17898], 18⟩, [⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩, ⟨![2496, 2496, 2496, 2672, 2848, 4992], 5⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![1466, 1466, 1466, 1698, 1772, 2932], 3⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 8, 9], ![0, 6, 7, 3, 8, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨79, 0⟩], ⟨106704, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 61990⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 61990⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk055 massD6Chunk055_checked ⟨12, by decide⟩],
    95361242991169959064005978508918457734773115123110292580612586080317819295741846317170688⟩]

theorem geometryD6Chunk115_checked :
    geometryD6Chunk115.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
