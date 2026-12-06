import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part12
import Goldbach.DoubleSieve6Data225MassD6Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk177 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7924, 8470, 8786, 9148, 11590, 11682], 16⟩, [⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 9552⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨40848, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩], ⟨49808, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨4, by decide⟩],
    95361238248333220909105206118871702147624390863951314006178945714238417476412424423735296⟩,
  ⟨⟨⟨![10582, 11054, 11430, 12061, 15019, 15454], 21⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 6, 4, 5], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 4], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 6, 7, 4], ![0, 10, 11, 6, 4, 5], ![0, 10, 11, 12, 6, 5], ![0, 10, 11, 9, 6, 7], ![0, 10, 9, 2, 6, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 9⟩], ⟨2696, 0⟩⟩, [0, 5], [1, 2, 6, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨9, 0⟩], ⟨0, 24648⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1234⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 12]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 33608⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨12182, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 38152⟩⟩, [5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 71760⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 87960⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨0, 79⟩], ⟨0, 70440⟩⟩, [8, 9], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨9770, 0⟩⟩, [8, 9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 14⟩], ⟨46560, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 6, 2], [4, 6, 6, 6, 6, 2], [6, 6, 6, 6, 2], [7, 8, 9, 10], [8, 9, 10], [11, 10], [10], []],
    [VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨17, by decide⟩],
    95361238248333220909105206118871702147627313867225975812015353045218223814783602698223616⟩]

theorem geometryD6Chunk177_checked :
    geometryD6Chunk177.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk178 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12757, 13063, 13564, 14445, 17951, 18220], 25⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1744, 2176, 2176], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 3, 6, 8], ![0, 1, 9, 3, 7, 8], ![0, 1, 9, 3, 6, 8], ![0, 1, 9, 10, 6, 8], ![0, 11, 1, 2, 4, 5], ![0, 11, 12, 2, 7, 8], ![0, 11, 13, 3, 7, 8], ![0, 11, 13, 3, 6, 8], ![0, 11, 13, 12, 7, 8], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 5, 6], ![0, 11, 2, 3, 7, 8], ![0, 11, 2, 3, 6, 8]], [
      ⟨⟨![⟨0, 111⟩, ⟨65, 0⟩, ⟨0, 23⟩, ⟨0, 111⟩, ⟨0, 46⟩], ⟨0, 132608⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 111⟩, ⟨0, 46⟩], ⟨0, 132608⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 83⟩, ⟨0, 46⟩], ⟨0, 101696⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4166, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨30424, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨111, 0⟩, ⟨46, 0⟩], ⟨132608, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34970⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨0, 4058⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 47830⟩⟩, [8], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨46, 0⟩], ⟨51888, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 2080⟩, ⟨910, 0⟩, ⟨1761, 0⟩, ⟨0, 2139⟩, ⟨0, 2990⟩], ⟨0, 3015616⟩⟩, [9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨263, 0⟩, ⟨263, 0⟩, ⟨0, 1761⟩, ⟨1495, 0⟩, ⟨2990, 0⟩], ⟨2304640, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2080, 0⟩, ⟨0, 1554⟩, ⟨0, 1761⟩, ⟨1495, 0⟩, ⟨2990, 0⟩], ⟨2304640, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 2287⟩, ⟨1761, 0⟩, ⟨1761, 0⟩, ⟨0, 1495⟩, ⟨0, 2990⟩], ⟨0, 2304640⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 9, 10, 10, 10, 10], [6, 11, 12, 12, 12, 12], [11, 12, 12, 12, 12], [12, 12, 12, 12], [13, 14, 14], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨33, by decide⟩],
    95361238248333220909105206118871702147627313153602129459035570972400267618711221594750976⟩]

theorem geometryD6Chunk178_checked :
    geometryD6Chunk178.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk179 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7636, 7830, 8248, 8610, 10351, 11325], 15⟩, [⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 4, 7], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 10, 6, 3, 7, 8], ![0, 10, 6, 3, 4, 7], ![0, 10, 6, 3, 4, 5], ![0, 10, 9, 3, 4, 5], ![0, 10, 11, 6, 3, 8], ![0, 10, 11, 6, 3, 5], ![0, 10, 11, 12, 3, 8], ![0, 10, 11, 9, 3, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 4], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 88552⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [1, 5, 9, 11], [2, 6, 10, 12]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 102⟩, ⟨0, 37⟩], ⟨0, 138360⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 88552⟩⟩, [5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 16792⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 93⟩, ⟨0, 28⟩], ⟨0, 100208⟩⟩, [9, 10], [12]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0], [3, 5, 1, 6, 6, 6, 6], [5, 1, 6, 6, 6, 6], [1, 6, 6, 6, 6], [7, 7, 7, 7], [3, 8, 9], [8, 9], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk096 massD6Chunk096_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨3, by decide⟩],
    95361238248333220909105206118871702147627313911827466209074064027089203901277332303773696⟩]

theorem geometryD6Chunk179_checked :
    geometryD6Chunk179.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
