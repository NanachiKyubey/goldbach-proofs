import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk076 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4684, 5080, 5168, 5212, 7840, 8016], 10⟩, [⟨![1392, 1568, 1568, 1568, 2352, 2352], 3⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨8, by decide⟩],
    95361242991177196069583310771132810186941819086171484884665637233571275410437857584611328⟩,
  ⟨⟨⟨![6614, 6908, 7070, 7606, 10767, 11435], 14⟩, [⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨65, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨65, 0⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨77016, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨50104, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨25052, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk034 massD6Chunk034_checked ⟨13, by decide⟩],
    95361242991177196069583310771132810186944742089446146690502044564551081748809035859099648⟩]

theorem geometryD6Chunk076_checked :
    geometryD6Chunk076.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk077 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7616, 7734, 7970, 8868, 12511, 12901], 16⟩, [⟨![464, 464, 464, 566, 821, 821], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1466, 1466, 1466, 1698, 2352, 2352], 3⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 6, 7, 5], ![0, 9, 1, 4, 8, 5], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 6, 7, 5], ![0, 9, 10, 11, 7, 5]], [
      ⟨⟨![⟨125, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨187024, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨236832, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨133200, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨0, 125⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 187024⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨236832, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨183008, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨9, by decide⟩],
    95361242991177196069583310771132810186944741375822300337522262491733125552736654755627008⟩,
  ⟨⟨⟨![6614, 6827, 7151, 7606, 10605, 11597], 14⟩, [⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 3, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨0, 7⟩], ⟨0, 37504⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨0, 25200⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨28624, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩], ⟨0, 25200⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk035 massD6Chunk035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨0, by decide⟩],
    95361242991177196069583310771132810186944742134047637087560755546422061835302765464649728⟩]

theorem geometryD6Chunk077_checked :
    geometryD6Chunk077.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk078 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11372, 11798, 12122, 12976, 16981, 21151], 24⟩, [⟨![464, 464, 464, 566, 714, 928], 1⟩, ⟨![464, 464, 464, 464, 872, 872], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 464, 464, 566, 770, 872], 1⟩, ⟨![464, 464, 464, 464, 816, 928], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![508, 508, 508, 508, 640, 928], 1⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1466, 1698, 1920, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 8, 3, 6, 7], ![0, 9, 1, 2, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 11, 12, 2], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 3, 6, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 11, 2, 5], ![0, 13, 14, 11, 12, 2], ![0, 13, 14, 15, 2, 7], ![0, 13, 14, 15, 12, 2], ![0, 13, 10, 2, 4, 5], ![0, 13, 10, 11, 2, 5], ![0, 13, 10, 11, 12, 2]], [
      ⟨⟨![⟨1820, 0⟩, ⟨0, 1820⟩, ⟨851, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨3396600, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1820, 0⟩, ⟨0, 1428⟩, ⟨459, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨3396600, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1428⟩, ⟨0, 1428⟩, ⟨459, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨1889528, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 8⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 25376⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨103632, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 18⟩, ⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 12688⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 12688⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨51816, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨25908, 0⟩⟩, [8, 9, 11, 13, 14], [10, 12, 15, 16]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨0, 65⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 237⟩, ⟨0, 65⟩], ⟨0, 277528⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 5864⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨0, 9704⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 51816⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 101⟩, ⟨0, 29⟩], ⟨0, 118240⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 10, 10, 15, 15, 15], [10, 10, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk036 massD6Chunk036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk037 massD6Chunk037_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨0, by decide⟩],
    95361242991177196069583310771132810186944742134221861658775238932398456180741518747762688⟩]

theorem geometryD6Chunk078_checked :
    geometryD6Chunk078.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk079 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5672, 6200, 6624, 6736, 8880, 9088], 12⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 2, 6, 5], ![0, 2, 3, 4, 5, 9], ![0, 2, 3, 6, 5, 9], ![0, 2, 3, 6, 10, 9], ![0, 2, 7, 3, 4, 9], ![0, 2, 7, 3, 10, 9], ![0, 2, 7, 10, 9, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 6200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [0, 1, 4, 5, 6], [2, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨7, 0⟩, ⟨0, 30⟩, ⟨14, 0⟩], ⟨4776, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 63392⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 41440⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1], [5, 1, 1, 1], [1, 1, 1], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨10, by decide⟩],
    95361242991177196069583310757850070596005140922347214728319264617947685185752132308959232⟩]

theorem geometryD6Chunk079_checked :
    geometryD6Chunk079.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
