import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk061 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7755, 7968, 8292, 8710, 11960, 12915], 16⟩, [⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 7, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨14, 0⟩], ⟨25200, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 33020⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨14, 0⟩], ⟨25200, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 51⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 53440⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨9, by decide⟩],
    95361242991177196069583310771132417868086280466499897350721805067271055726317862614204416⟩,
  ⟨⟨⟨![6785, 7295, 7496, 7738, 10476, 10610], 14⟩, [⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨50400, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨14, 0⟩], ⟨0, 21656⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 7⟩, ⟨0, 44⟩, ⟨14, 0⟩], ⟨0, 10680⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨14, by decide⟩],
    95361242991177196069583310770705574950077063126682911467048565438125309136014474991370240⟩]

theorem geometryD6Chunk061_checked :
    geometryD6Chunk061.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk062 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7787, 8209, 8521, 8884, 11921, 12278], 16⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 9, 6, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 3, 4, 5, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨79, 0⟩, ⟨0, 23⟩], ⟨30360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35880⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩], ⟨0, 63352⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩], ⟨0, 13544⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 23⟩], ⟨0, 135112⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 23⟩], ⟨0, 113160⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 5, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [6, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk021 massD6Chunk021_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨2, by decide⟩],
    95361242991177196069583310770705574950079986129957573272884972769105115474385653265858560⟩]

theorem geometryD6Chunk062_checked :
    geometryD6Chunk062.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk063 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8362, 8548, 8971, 9464, 12867, 12988], 17⟩, [⟨![501, 501, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![1002, 1002, 1002, 1132, 1531, 1531], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 5, 7], ![0, 10, 8, 9, 2, 7], ![0, 10, 8, 2, 4, 5], ![0, 10, 8, 2, 5, 7], ![0, 10, 11, 9, 2, 7]], [
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨74, 0⟩], ⟨61440, 0⟩⟩, [0, 1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨37, 0⟩], ⟨19744, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩], ⟨44648, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 30720⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨30, 0⟩, ⟨37, 0⟩], ⟨55624, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [4, 4, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨12, by decide⟩],
    95361242991177196069583310770705574950079985416333726919905190696287159278313272162385920⟩]

theorem geometryD6Chunk063_checked :
    geometryD6Chunk063.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk064 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6871, 7033, 7519, 7724, 10200, 11053], 14⟩, [⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 6, 4, 7], ![0, 1, 6, 4, 8, 7], ![0, 9, 6, 4, 8, 7], ![0, 9, 10, 6, 4, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 6, 4, 7], ![0, 10, 11, 2, 3, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35880, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 7⟩], ⟨0, 148⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩, ⟨14, 0⟩], ⟨47152, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨65, 0⟩, ⟨7, 0⟩], ⟨59456, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 65⟩, ⟨0, 14⟩], ⟨0, 47152⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4], [4, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨22, by decide⟩],
    95361242991177196069583310770705574950079986174559063669943683750976095560879382871408640⟩]

theorem geometryD6Chunk064_checked :
    geometryD6Chunk064.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
