import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk180 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10234, 10474, 10892, 11486, 12734, 16180], 20⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![1568, 1568, 1568, 1744, 1744, 2608], 3⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 3, 4], ![0, 13, 6, 7, 8, 4], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 7, 3, 4], ![0, 13, 14, 7, 8, 4], ![0, 13, 14, 15, 8, 4], ![0, 13, 14, 15, 11, 4], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 4, 5, 6, 7], [1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [1, 8, 11, 12, 13], [2, 3, 9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨49808, 0⟩⟩, [2, 9, 14], [3, 10, 15]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨0, 46168⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨71960, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 25392⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4472⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨84, 0⟩, ⟨0, 69⟩, ⟨61, 0⟩, ⟨0, 23⟩], ⟨15272, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨84, 0⟩, ⟨0, 69⟩, ⟨0, 111⟩, ⟨0, 23⟩], ⟨0, 82080⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 88⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 74808⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 107⟩, ⟨0, 93⟩, ⟨0, 28⟩], ⟨0, 144112⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 172⟩, ⟨0, 0⟩, ⟨0, 65⟩], ⟨0, 169112⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨71960, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 8, 8, 8, 9, 9, 9, 9, 9, 9], [4, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 10, 3, 3, 3, 3, 3, 3], [11, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 12, 12, 13, 13], [12, 12, 13, 13], [14, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk097 massD6Chunk097_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk098 massD6Chunk098_checked ⟨4, by decide⟩],
    95361238248333220909105206118871702147627313912001690780288547413065598246716085586886656⟩]

theorem geometryD6Chunk180_checked :
    geometryD6Chunk180.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
