import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part06
import Goldbach.DoubleSieve6Data225MassD6Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk096 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6416, 7190, 7274, 7316, 9119, 9485], 13⟩, [⟨![464, 566, 566, 566, 719, 719], 1⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 566, 696, 770], 1⟩, ⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 566, 733, 733], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 5, 6, 7, 8], ![0, 9, 1, 2, 3, 4], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 6, 7], ![0, 10, 1, 6, 7, 8], ![0, 10, 11, 1, 2, 7], ![0, 10, 11, 1, 7, 8], ![0, 10, 11, 12, 1, 8]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 56304⟩⟩, [0, 4], [1, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [0, 1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 3248⟩⟩, [0, 1, 2, 5, 6, 8], [3, 7, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩], ⟨189504, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨0, 5904⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨88, 0⟩, ⟨28, 0⟩], ⟨43904, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 30⟩, ⟨44, 0⟩, ⟨14, 0⟩], ⟨21952, 0⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0], [1, 2, 5, 5, 5], [2, 5, 5, 5], [5, 5, 5], [2, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨24, by decide⟩],
    95361242991177196069360887803992928342711676103255363750726341649569002593525658896302080⟩,
  ⟨⟨⟨![5024, 5520, 5576, 5632, 6876, 7372], 10⟩, [⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 552, 552, 566, 696, 770], 1⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 9, 2], ![0, 6, 7, 8, 2, 3]], [
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨69848, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨3248, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨6496, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 56304⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk048 massD6Chunk048_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨1, by decide⟩],
    95361242991177196069360887803992928342714599106530025556562748980548808931896837170790400⟩]

theorem geometryD6Chunk096_checked :
    geometryD6Chunk096.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk097 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5024, 5492, 5604, 5632, 6820, 7428], 10⟩, [⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨73096, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6496, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨56304, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨7728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨6, by decide⟩],
    95361242991177196069360887803992928342714599151131515953621459962419789018390566776340480⟩]

theorem geometryD6Chunk097_checked :
    geometryD6Chunk097.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk098 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8582, 9384, 9496, 9552, 10818, 13368], 17⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 7, 3, 4], ![0, 13, 1, 7, 8, 4], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 10, 11, 12], ![0, 13, 14, 15, 11, 12], ![0, 13, 14, 15, 16, 12], ![0, 13, 14, 7, 3, 4], ![0, 13, 14, 7, 8, 4], ![0, 13, 14, 15, 8, 4], ![0, 13, 14, 15, 11, 4], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4]], [
      ⟨⟨![⟨357, 0⟩, ⟨0, 0⟩, ⟨259, 0⟩, ⟨2503, 0⟩, ⟨259, 0⟩], ⟨1901952, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 90264⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [1, 8, 11, 12, 13], [2, 3, 9, 10, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨7728, 0⟩⟩, [2, 9, 17], [3, 10, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34352⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨23, 0⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 193328⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 144⟩], ⟨0, 225024⟩⟩, [8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨116, 0⟩, ⟨0, 14⟩], ⟨0, 7924⟩⟩, [8, 9, 10], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨111, 0⟩, ⟨0, 153⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 193328⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 131504⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 130⟩, ⟨111, 0⟩, ⟨111, 0⟩, ⟨0, 352⟩, ⟨0, 88⟩], ⟨0, 193328⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 65752⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 44⟩], ⟨0, 65752⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨58, 0⟩, ⟨0, 7⟩], ⟨0, 3962⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 77246⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 37⟩], ⟨0, 84974⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 7728⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [21], [22]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [4, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 12, 13, 13, 13, 3, 3, 3, 3, 3, 3], [14, 13, 13, 13, 3, 3, 3, 3, 3, 3], [13, 13, 13, 3, 3, 3, 3, 3, 3], [15, 15, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [4, 18, 18, 19, 19], [18, 18, 19, 19], [20, 21, 21], [21, 21], [22], []],
    [VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk049 massD6Chunk049_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk050 massD6Chunk050_checked ⟨5, by decide⟩],
    95361242991177196069360887803992928342714599151305740524835943348396183363829320059453440⟩]

theorem geometryD6Chunk098_checked :
    geometryD6Chunk098.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
