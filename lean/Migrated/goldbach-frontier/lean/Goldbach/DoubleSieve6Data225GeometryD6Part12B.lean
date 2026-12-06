import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk059 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7755, 8049, 8211, 8710, 12122, 12753], 16⟩, [⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩, ⟨0, 37⟩], ⟨115288, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨181, 0⟩, ⟨28, 0⟩], ⟨232288, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨50104, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨25052, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨9, by decide⟩],
    95361242991177196069583310771132417868086280421898406953663094085400075639824133008654336⟩,
  ⟨⟨⟨![8221, 8548, 8830, 9464, 13008, 13129], 17⟩, [⟨![464, 515, 515, 566, 770, 770], 1⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 5, 6, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 7, 4, 5]], [
      ⟨⟨![⟨0, 102⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 163360⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨213168, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 125⟩, ⟨0, 74⟩], ⟨0, 213168⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨19, by decide⟩],
    95361242991177196069583310771107309461144732985219217442990481346917710026477495394500608⟩]

theorem geometryD6Chunk059_checked :
    geometryD6Chunk059.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk060 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9295, 9413, 9649, 10538, 14576, 14929], 19⟩, [⟨![1466, 1466, 1466, 1698, 2352, 2352], 3⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 501, 501, 566, 770, 798], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 508, 508, 552, 784, 784], 1⟩, ⟨![464, 501, 501, 566, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 11, 7, 3], ![0, 9, 10, 6, 7, 3], ![0, 9, 10, 6, 3, 4], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 3, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨37, 0⟩, ⟨58, 0⟩, ⟨58, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩], ⟨132640, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨58, 0⟩, ⟨58, 0⟩, ⟨95, 0⟩, ⟨37, 0⟩], ⟨157544, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 133200⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩], ⟨0, 132640⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 95⟩, ⟨0, 37⟩], ⟨0, 157544⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 44⟩, ⟨0, 58⟩, ⟨0, 95⟩, ⟨0, 37⟩], ⟨0, 157544⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩], ⟨0, 132640⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨24904, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk020 massD6Chunk020_checked ⟨29, by decide⟩],
    95361242991177196069583310771132417868086279708274560600683312012582119443751751905181696⟩,
  ⟨⟨⟨![6709, 7084, 7408, 7622, 10332, 11245], 14⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 5, 8], ![0, 6, 7, 4, 8, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨3248, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨102, 0⟩, ⟨14, 0⟩], ⟨105168, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨7, 0⟩], ⟨37504, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733743444554193028974401606646309043606103523328⟩]

theorem geometryD6Chunk060_checked :
    geometryD6Chunk060.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
