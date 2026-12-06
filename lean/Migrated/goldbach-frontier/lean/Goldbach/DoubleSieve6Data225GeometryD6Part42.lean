import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk206 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6797, 7134, 7302, 7808, 8374, 9385], 13⟩, [⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 2, 8, 4, 5], ![0, 1, 2, 8, 5, 6], ![0, 1, 2, 7, 6, 9], ![0, 1, 2, 8, 6, 9], ![0, 1, 2, 8, 10, 9], ![0, 11, 1, 3, 4, 5], ![0, 11, 1, 3, 5, 6], ![0, 11, 1, 3, 7, 6], ![0, 11, 1, 7, 6, 9], ![0, 11, 12, 7, 6, 9]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0, 8], [1, 2, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨51344, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨117000, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 107648⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨0, 51⟩], ⟨0, 122712⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12648, 0⟩⟩, [1, 9], [2, 10]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨66408, 0⟩⟩, [1, 2, 5], [3, 4, 6, 7]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨0, 11064⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨93, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨147912, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 51⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 5712⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩], ⟨0, 122712⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4], [5, 6, 6, 2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 2, 2, 2, 3, 4, 4, 4, 4], [7, 2, 2, 2, 3, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 3, 4, 4, 4, 4], [8, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [0, 0, 0, 0], [5, 9, 10], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk massD6Chunk146 massD6Chunk146_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk146 massD6Chunk146_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk146 massD6Chunk146_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk146 massD6Chunk146_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨8, by decide⟩],
    95361238248333220908889470598379548108264544522179102213767797458689447779713149569073152⟩]

theorem geometryD6Chunk206_checked :
    geometryD6Chunk206.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk207 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7414, 7728, 7840, 8244, 8680, 10494], 14⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 2, 8, 7, 6], ![0, 1, 9, 4, 5, 6], ![0, 1, 9, 4, 7, 6], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 10, 4, 7], ![0, 11, 9, 4, 5, 6], ![0, 11, 9, 4, 7, 6], ![0, 11, 9, 3, 4, 5], ![0, 11, 9, 10, 4, 7], ![0, 11, 12, 4, 5, 6], ![0, 11, 12, 4, 7, 6], ![0, 11, 12, 13, 5, 6], ![0, 11, 12, 10, 4, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 65656⟩⟩, [0], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12648, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50592, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 50592⟩⟩, [1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [4, 6, 8, 10], [5, 7, 9, 11]⟩,
      ⟨⟨![⟨116, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨128064, 0⟩⟩, [4, 5, 8, 9], [6, 10]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 51⟩, ⟨79, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨30912, 0⟩⟩, [4, 5, 8, 9], [7, 11]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 130⟩, ⟨0, 14⟩], ⟨0, 209568⟩⟩, [8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 15848⟩⟩, [8, 9, 10, 11], [15]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨36, 0⟩, ⟨0, 0⟩], ⟨52392, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 65⟩, ⟨0, 7⟩], ⟨0, 104784⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1670, 0⟩⟩, [12, 13, 14], [15]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2], [4, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2], [6, 7, 8, 2, 2, 2, 2, 2, 2, 2, 2], [7, 8, 2, 2, 2, 2, 2, 2, 2, 2], [6, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2], [6, 7, 8, 9, 9, 9, 10], [7, 8, 9, 9, 9, 10], [6, 9, 9, 9, 10], [9, 9, 9, 10], [11, 12, 13], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk147 massD6Chunk147_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨2, by decide⟩],
    95361238248333220908889470598379548108264544522353326784982280844665842125151902852186112⟩,
  ⟨⟨⟨![4346, 4458, 4500, 4556, 5456, 5484], 8⟩, [⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨3, by decide⟩],
    95361238248333220905438597424984266214544243543164437284647124659753468077266979577135104⟩]

theorem geometryD6Chunk207_checked :
    geometryD6Chunk207.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk208 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7078, 7218, 7302, 7683, 8583, 8936], 13⟩, [⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 7, 2, 3, 4, 5], ![0, 7, 6, 2, 3, 5], ![0, 7, 8, 2, 3, 4], ![0, 7, 8, 9, 10, 4], ![0, 7, 8, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2366⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨107648, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 116⟩, ⟨0, 116⟩, ⟨0, 195⟩, ⟨0, 167⟩], ⟨0, 382104⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨116, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨122904, 0⟩⟩, [2], [4, 5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨116, 0⟩, ⟨79, 0⟩, ⟨51, 0⟩], ⟨173304, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨0, 5160⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 23⟩], ⟨0, 66600⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 4, 4, 4], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨10, by decide⟩],
    95361238248333220905438597424984266214547166546439099090483531990733274415638157851623424⟩]

theorem geometryD6Chunk208_checked :
    geometryD6Chunk208.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk209 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11990, 12158, 12368, 13532, 14453, 14699], 22⟩, [⟨![1656, 1656, 1698, 1930, 1930, 1930], 3⟩, ⟨![552, 552, 566, 566, 682, 682], 1⟩, ⟨![552, 552, 552, 624, 624, 696], 1⟩, ⟨![552, 552, 566, 624, 624, 682], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![538, 566, 566, 631, 631, 668], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![552, 552, 552, 566, 682, 696], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩, ⟨![552, 552, 552, 566, 689, 689], 1⟩, ⟨![552, 552, 552, 648, 648, 648], 1⟩, ⟨![1614, 1698, 1698, 1930, 1930, 1930], 3⟩, ⟨![1614, 1614, 1698, 1958, 1958, 1958], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 7, 5], ![0, 1, 6, 2, 8, 9], ![0, 1, 6, 2, 7, 9], ![0, 1, 6, 2, 4, 5], ![0, 10, 1, 6, 8, 9], ![0, 11, 10, 6, 8, 9], ![0, 11, 12, 6, 7, 5], ![0, 11, 12, 6, 4, 5], ![0, 11, 12, 13, 6, 4], ![0, 11, 6, 2, 7, 5], ![0, 11, 6, 2, 8, 9], ![0, 11, 6, 2, 7, 9], ![0, 11, 6, 2, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨14, 0⟩, ⟨28, 0⟩], ⟨0, 26232⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3034, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨0, 26232⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 29⟩, ⟨7, 0⟩, ⟨14, 0⟩], ⟨4824, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 29⟩, ⟨7, 0⟩, ⟨14, 0⟩], ⟨4824, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 65⟩, ⟨116, 0⟩, ⟨0, 28⟩, ⟨0, 56⟩], ⟨0, 19296⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨0, 7⟩, ⟨0, 14⟩], ⟨0, 4824⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 0⟩, ⟨0, 116⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨0, 116178⟩⟩, [5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨0, 46560⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 181⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 51⟩, ⟨0, 123⟩], ⟨0, 244680⟩⟩, [6], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 71760⟩⟩, [7, 10, 11, 12], [8, 13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨29040, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 14520⟩⟩, [7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨35880, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨35880, 0⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨58, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨0, 35880⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 5, 1, 2, 2, 2, 2, 2, 2, 2, 2], [6, 5, 1, 2, 2, 2, 2, 2, 2, 2, 2], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2], [7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12], [11, 12, 12, 12, 12], [12, 12, 12, 12], [13, 14, 10], [15, 10], [10], []],
    [VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk148 massD6Chunk148_checked ⟨24, by decide⟩],
    95361238248333220905438597424984266214547165832815252737503749917915318219565776748150784⟩]

theorem geometryD6Chunk209_checked :
    geometryD6Chunk209.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
