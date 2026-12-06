import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk193 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7791, 8776, 9000, 9435, 10477, 12121], 16⟩, [⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 6, 7, 4], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 11, 7, 4], ![0, 9, 10, 11, 12, 4], ![0, 9, 10, 13, 3, 4], ![0, 9, 10, 13, 12, 4], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 13, 3, 4, 5], ![0, 9, 13, 12, 4, 5], ![0, 9, 13, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 13, 3, 4, 5], ![0, 15, 13, 12, 4, 5], ![0, 15, 13, 12, 14, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩], ⟨38936, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩], ⟨107256, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨17184, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨9, 0⟩], ⟨31656, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 9⟩], ⟨0, 13544⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨1328, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 33024⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 49416⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 51⟩, ⟨65, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨9744, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [4, 5, 6, 7, 8, 9], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 73096⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 32240⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17176, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2264⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨784, 0⟩, ⟨0, 459⟩, ⟨585, 0⟩, ⟨1036, 0⟩, ⟨0, 0⟩], ⟨1092336, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 784⟩, ⟨459, 0⟩, ⟨1495, 0⟩, ⟨0, 1036⟩, ⟨0, 0⟩], ⟨84944, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 55912⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 96760⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 74⟩, ⟨74, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 33934⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2440, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1336, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3034, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [6, 6, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [11, 12, 12, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [12, 12, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [13, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [8, 8, 8, 9, 9, 9, 10, 10, 10, 10], [14, 15, 16, 16, 16, 10, 10, 10, 10], [15, 16, 16, 16, 10, 10, 10, 10], [16, 16, 16, 10, 10, 10, 10], [17, 17, 10, 10, 10, 10], [18, 10, 10, 10, 10], [10, 10, 10, 10], [19, 19, 19], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨25, by decide⟩],
    95361238248333220908889523254525382386857893481192944048983956906237148054268776724561920⟩]

theorem geometryD6Chunk193_checked :
    geometryD6Chunk193.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
