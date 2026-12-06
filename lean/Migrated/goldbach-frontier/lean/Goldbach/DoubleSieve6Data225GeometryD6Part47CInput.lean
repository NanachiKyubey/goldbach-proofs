import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk235Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8626, 9854, 10352, 10612, 10972, 14384], 18⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![464, 566, 600, 600, 600, 770], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 9, 6, 10, 5], ![0, 1, 9, 11, 8, 5], ![0, 1, 9, 11, 10, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 6, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 4, 5], ![0, 13, 2, 7, 8, 5], ![0, 13, 2, 9, 6, 5], ![0, 13, 2, 9, 8, 5], ![0, 13, 14, 9, 6, 5], ![0, 13, 14, 9, 8, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 16, 7, 4, 5], ![0, 13, 16, 7, 8, 5], ![0, 13, 16, 15, 8, 5], ![0, 14, 9, 6, 10, 5], ![0, 14, 9, 11, 8, 5], ![0, 14, 9, 11, 10, 5], ![0, 14, 17, 11, 8, 5], ![0, 14, 17, 11, 10, 5], ![0, 14, 17, 15, 8, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 13018⟩⟩, [0, 9, 12], [1, 10, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [0, 1, 4, 12, 13, 16, 18], [2, 3, 5, 14, 15, 17, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 28866⟩⟩, [0, 1, 12, 13], [4, 5, 16, 17]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 20⟩, ⟨0, 3⟩, ⟨17, 0⟩, ⟨0, 14⟩], ⟨0, 25704⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 23664⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 566⟩⟩, [2, 14, 21], [3, 15, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 3⟩, ⟨17, 0⟩, ⟨0, 14⟩], ⟨0, 11320⟩⟩, [2, 3, 14, 15], [4, 5, 16, 17]⟩,
      ⟨⟨![⟨0, 1581⟩, ⟨0, 1020⟩, ⟨560, 0⟩, ⟨0, 280⟩, ⟨0, 280⟩], ⟨0, 1310904⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨28866, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [7, 25, 27], [8, 26, 28]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 26010⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 27, 28], [20, 21, 22, 23, 29]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨49808, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2264⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 714⟩, ⟨0, 1887⟩, ⟨0, 1565⟩, ⟨0, 518⟩, ⟨0, 518⟩], ⟨0, 2871504⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨0, 714⟩, ⟨0, 1887⟩, ⟨0, 2405⟩, ⟨0, 518⟩, ⟨0, 518⟩], ⟨0, 3346944⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [11, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 1, 1, 2, 2, 6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [1, 1, 2, 2, 6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [7, 8, 8, 6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [8, 8, 6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [1, 6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [6, 6, 6, 13, 13, 13, 14, 14, 14, 14, 14, 14], [1, 13, 15, 15, 15, 14, 14, 14, 14, 14, 14], [13, 15, 15, 15, 14, 14, 14, 14, 14, 14], [15, 15, 15, 14, 14, 14, 14, 14, 14], [7, 16, 14, 14, 14, 14, 14, 14], [16, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [17, 17, 18, 18, 18], [11, 18, 18, 18], [18, 18, 18], [11, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk158 massD6Chunk158_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk159 massD6Chunk159_checked ⟨19, by decide⟩],
    95360024080275579828220198590833629947505568904203627899773875111930924534442254221180928⟩

end Goldbach.DS6.Finite
