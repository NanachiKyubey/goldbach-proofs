import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk153Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8636, 9936, 10104, 10606, 10952, 14566], 18⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 6, 8, 7, 5], ![0, 1, 6, 9, 8, 5], ![0, 1, 6, 9, 4, 5], ![0, 10, 6, 8, 7, 5], ![0, 10, 6, 9, 8, 5], ![0, 10, 6, 9, 4, 5], ![0, 10, 11, 8, 7, 5], ![0, 10, 11, 12, 7, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 14, 9, 8, 5], ![0, 10, 14, 9, 4, 5], ![0, 10, 14, 11, 8, 5], ![0, 10, 14, 11, 13, 5], ![0, 10, 14, 15, 4, 5], ![0, 10, 14, 15, 13, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 6, 7, 5], ![0, 16, 2, 6, 4, 5], ![0, 16, 17, 3, 4, 5], ![0, 16, 17, 15, 4, 5], ![0, 16, 17, 15, 13, 5], ![0, 16, 10, 6, 7, 5], ![0, 16, 10, 6, 4, 5], ![0, 16, 10, 12, 7, 5], ![0, 16, 10, 12, 13, 5], ![0, 16, 10, 15, 4, 5], ![0, 16, 10, 15, 13, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 18112⟩⟩, [0, 18], [1, 2, 19, 20]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 31104⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19, 20], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨9056, 0⟩⟩, [1, 4, 7, 12, 19, 24], [2, 5, 8, 13, 20, 25]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 47248⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [6, 7, 8, 12, 13, 24, 25], [9, 10, 11, 14, 15, 26, 27]⟩,
      ⟨⟨![⟨0, 714⟩, ⟨0, 1887⟩, ⟨0, 2405⟩, ⟨0, 518⟩, ⟨0, 518⟩], ⟨0, 3346944⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨56304, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨406, 0⟩, ⟨1073, 0⟩, ⟨0, 1073⟩, ⟨0, 259⟩, ⟨147, 0⟩], ⟨124992, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6496⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨21, 0⟩], ⟨0, 9056⟩⟩, [10, 14, 26], [11, 15, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [12, 13, 18, 19, 20, 24, 25], [16, 17, 21, 22, 23, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨24904, 0⟩⟩, [14, 15, 26, 27], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2264⟩⟩, [16, 22, 28], [17, 23, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2264⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 49808⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 7, 7, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [0, 0, 13, 13, 13, 2, 2, 2, 2, 2, 2], [4, 13, 13, 13, 2, 2, 2, 2, 2, 2], [13, 13, 13, 2, 2, 2, 2, 2, 2], [16, 16, 17, 17, 17, 17, 17, 17], [15, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [4, 7, 7, 13, 13], [7, 7, 13, 13], [12, 14, 14], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk075 massD6Chunk075_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk076 massD6Chunk076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk076 massD6Chunk076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk076 massD6Chunk076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk076 massD6Chunk076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk076 massD6Chunk076_checked ⟨4, by decide⟩],
    95361238248333220908889523254525394646822220408478035486974657494687011349620507476492288⟩

end Goldbach.DS6.Finite
