import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk211 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6540, 6624, 6750, 7003, 7425, 8858], 12⟩, [⟨![552, 552, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 60980⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 68904⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 116⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 121960⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 116⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 137808⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 72152⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨7, by decide⟩],
    95361238248333220905438597424984266214547166591214814058756726358580648847570640740286464⟩,
  ⟨⟨⟨![4374, 4486, 4500, 4556, 5428, 5456], 8⟩, [⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨8, by decide⟩],
    95361238248333220022015065035792101422895493171705179370905176221943989016463878930825216⟩]

theorem geometryD6Chunk211_checked :
    geometryD6Chunk211.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk212 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7134, 7274, 7302, 7669, 8541, 8880], 13⟩, [⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 5], ![0, 6, 7, 9, 2, 4], ![0, 6, 7, 9, 10, 4], ![0, 6, 8, 2, 3, 5], ![0, 8, 1, 2, 3, 5]], [
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2366⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨0, 14904⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 107648⟩⟩, [1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 116⟩, ⟨0, 195⟩, ⟨0, 167⟩], ⟨0, 325800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 79⟩, ⟨116, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨66600, 0⟩⟩, [2], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 51344⟩⟩, [2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨116, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨117000, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨66600, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1], [2, 2, 2, 2, 1, 3], [4, 5, 5, 6, 3], [7, 7, 6, 3], [8, 6, 3], [6, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨16, by decide⟩],
    95361238248333220022015065035792101422898416174979841176741583552923795354835057205313536⟩]

theorem geometryD6Chunk212_checked :
    geometryD6Chunk212.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk213 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10998, 11166, 11236, 12194, 13087, 13319], 20⟩, [⟨![566, 566, 566, 634, 634, 634], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![552, 552, 552, 566, 689, 689], 1⟩, ⟨![552, 552, 552, 648, 648, 648], 1⟩, ⟨![1614, 1698, 1698, 1930, 1930, 1930], 3⟩, ⟨![1656, 1656, 1698, 1930, 1930, 1930], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 8], ![0, 1, 2, 4, 6, 8], ![0, 1, 3, 4, 9, 5], ![0, 10, 1, 2, 7, 8], ![0, 11, 1, 4, 9, 5], ![0, 11, 1, 4, 6, 5], ![0, 11, 1, 4, 7, 8], ![0, 11, 1, 4, 6, 8], ![0, 11, 10, 1, 7, 8], ![0, 11, 12, 1, 6, 5], ![0, 11, 12, 1, 9, 5], ![0, 11, 12, 13, 1, 9]], [
      ⟨⟨![⟨0, 9⟩, ⟨65, 0⟩, ⟨0, 116⟩, ⟨28, 0⟩, ⟨56, 0⟩], ⟨19296, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨58, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3, 11], [4, 12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3034, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨6432, 0⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 29⟩, ⟨7, 0⟩, ⟨14, 0⟩], ⟨4824, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 29⟩, ⟨7, 0⟩, ⟨14, 0⟩], ⟨4824, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨0, 7⟩, ⟨0, 14⟩], ⟨0, 4824⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨0, 14806⟩⟩, [5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨58, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨99, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨82, 0⟩], ⟨139200, 0⟩⟩, [6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨48, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨33600, 0⟩⟩, [6, 7, 8, 9], [11, 12, 13]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨51, 0⟩, ⟨0, 116⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨79, 0⟩, ⟨0, 116⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 181⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨41, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨8400, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 44⟩, ⟨72, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨50400, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 9, 10, 10, 10], [11, 12, 9, 10, 10, 10], [13, 9, 10, 10, 10], [9, 10, 10, 10], [14, 14, 14], [1, 15], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨30, by decide⟩],
    95361238248333220022015065035792101422898415461355994823761801480105839158762676101840896⟩]

theorem geometryD6Chunk213_checked :
    geometryD6Chunk213.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk214 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5520, 5576, 5632, 5929, 6467, 6876], 10⟩, [⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 7, 3, 6, 8], ![0, 9, 1, 2, 4, 5]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨130, 0⟩, ⟨102, 0⟩], ⟨199448, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨116, 0⟩, ⟨130, 0⟩, ⟨102, 0⟩], ⟨265104, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨65, 0⟩, ⟨51, 0⟩], ⟨104400, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 99724⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk149 massD6Chunk149_checked ⟨35, by decide⟩],
    95361238248333220022015065035792101422898416219581331573800294534794775441328786810863616⟩,
  ⟨⟨⟨![6624, 6708, 6750, 7003, 7425, 8690], 12⟩, [⟨![566, 566, 566, 566, 566, 770], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![566, 566, 566, 617, 617, 668], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 4, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨102, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 15848⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 15848⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨81504, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨32828, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨32828, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk150 massD6Chunk150_checked ⟨9, by decide⟩],
    95361238248333220022015065035792101422898416219755556145014777920771169786767540093976576⟩]

theorem geometryD6Chunk214_checked :
    geometryD6Chunk214.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
