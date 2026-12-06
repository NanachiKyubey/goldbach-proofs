import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part15
import Goldbach.DoubleSieve6Data225MassD6Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk194Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8858, 9936, 10104, 10446, 11432, 14024], 18⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 552, 552, 566, 682, 784], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 552, 552, 566, 682, 710], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 566, 640, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 10, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 9, 10, 5], ![0, 1, 11, 9, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 9, 10, 5], ![0, 13, 8, 9, 4, 5], ![0, 13, 14, 9, 10, 5], ![0, 13, 14, 9, 4, 5], ![0, 13, 14, 15, 10, 5], ![0, 16, 11, 12, 7, 5], ![0, 16, 11, 12, 10, 5], ![0, 16, 11, 6, 7, 5], ![0, 16, 11, 6, 4, 5], ![0, 16, 11, 9, 10, 5], ![0, 16, 11, 9, 4, 5], ![0, 16, 17, 12, 7, 5], ![0, 16, 17, 12, 10, 5], ![0, 16, 17, 15, 10, 5], ![0, 16, 14, 9, 10, 5], ![0, 16, 14, 9, 4, 5], ![0, 16, 14, 15, 10, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨0, 2656⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 49416⟩⟩, [0, 1, 2, 8, 9, 20, 21], [3, 4, 5, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 66048⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 90264⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23], [12, 13, 14, 15, 16, 17, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨1328, 0⟩⟩, [1, 8, 20], [2, 9, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2264⟩⟩, [3, 12], [4, 5, 13, 14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34352⟩⟩, [3, 4, 5, 12, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2264, 0⟩⟩, [4, 10, 13, 15, 22, 27], [5, 11, 14, 16, 23, 28]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 32240⟩⟩, [6, 18, 24], [7, 19, 25]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨33024, 0⟩⟩, [6, 7, 18, 19], [8, 9, 20, 21]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17176, 0⟩⟩, [6, 7, 18, 19, 24, 25, 26], [10, 11, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 73088⟩⟩, [24, 25], [26]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 12, 12, 12, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 12, 12, 12, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 12, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 11, 11, 14, 14, 14, 3, 3, 3], [10, 10, 11, 11, 14, 14, 14, 3, 3, 3], [5, 1, 1, 14, 14, 14, 3, 3, 3], [1, 1, 14, 14, 14, 3, 3, 3], [8, 14, 14, 14, 3, 3, 3], [14, 14, 14, 3, 3, 3], [9, 15, 11, 11, 11], [15, 11, 11, 11], [11, 11, 11], [8, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk120 massD6Chunk120_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk121 massD6Chunk121_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk122 massD6Chunk122_checked ⟨8, by decide⟩],
    95361238248333220908889523254525382386857893481367168620198440292213542399707530007674880⟩

end Goldbach.DS6.Finite
