import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk056 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4696, 5436, 5492, 5632, 6002, 8742], 10⟩, [⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨42560, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 39136⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 39136⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨2748, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨30, by decide⟩],
    95361242991177196069583307363996933380984928952884519344669666992355612036711402296049664⟩,
  ⟨⟨⟨![5920, 6540, 6624, 6750, 7060, 10306], 12⟩, [⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 6, 7, 4], ![0, 9, 10, 11, 7, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 37600⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 29872⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 75200⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 33316⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 24904⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 17176⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨34352, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 15456⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨74, 0⟩, ⟨0, 14⟩], ⟨26428, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨40, by decide⟩],
    95361242991177196069576567377330145721036262199112764437001257706249976893591126410264576⟩]

theorem geometryD6Chunk056_checked :
    geometryD6Chunk056.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk057 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5864, 6624, 6708, 6750, 7088, 10166], 12⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 1, 9, 4, 5], ![0, 10, 11, 9, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩], ⟨0, 24904⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨56304, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨24904, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨49808, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨9, by decide⟩],
    95361242991177196069360887803992940602678926078416607391612160550869652313742297528270848⟩,
  ⟨⟨⟨![9502, 10431, 10565, 10874, 15159, 15469], 20⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 9, 10], ![0, 11, 1, 2, 3, 4], ![0, 11, 6, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 74⟩], ⟨0, 97136⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨46, 0⟩, ⟨0, 28⟩], ⟨0, 14336⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨1173, 0⟩, ⟨0, 518⟩], ⟨0, 107160⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨29568, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨74, 0⟩, ⟨0, 28⟩], ⟨29568, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2032⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1], [2, 2, 2, 3, 4, 4], [5, 5, 6, 4, 4], [7, 6, 4, 4], [6, 4, 4], [4, 4], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨17, by decide⟩],
    95361242991177196069583310771107309461141810695568401990133856088755859884178698223484928⟩]

theorem geometryD6Chunk057_checked :
    geometryD6Chunk057.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk058 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5788, 6184, 6272, 6316, 9232, 9408], 12⟩, [⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨18, by decide⟩],
    95361242991177196069583310771132417868083357418623745147826686754420269301452954734166016⟩,
  ⟨⟨⟨![9539, 10278, 10486, 11018, 15022, 15657], 20⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 3, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 6, 7, 3], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 11, 6, 4], ![0, 12, 2, 3, 4, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 10, 3, 4], ![0, 12, 9, 10, 11, 4], ![0, 12, 9, 10, 11, 13]], [
      ⟨⟨![⟨65, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨130368, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [0, 1, 2, 3, 10], [4, 5, 6, 7, 8, 9, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩], ⟨88552, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 58⟩, ⟨0, 14⟩], ⟨0, 50104⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨71560, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨71560, 0⟩⟩, [4, 5, 7], [6, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨121368, 0⟩⟩, [4, 5, 6, 11], [7, 8, 9, 12, 13]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨121368, 0⟩⟩, [7, 8, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨37, 0⟩], ⟨138360, 0⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [11, 12, 13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8], [6, 9, 8, 8, 8, 8, 8], [9, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8], [1, 1, 1, 10], [7, 7, 11], [9, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk019 massD6Chunk019_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733698843063795970263419735666222549876497973248⟩]

theorem geometryD6Chunk058_checked :
    geometryD6Chunk058.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
