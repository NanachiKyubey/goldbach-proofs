import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk040 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5734, 5780, 5803, 5849, 6272, 10162], 11⟩, [⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨1, by decide⟩],
    95361242991177196069576570681194765486761240171511111236802422469607893928482470977601536⟩,
  ⟨⟨⟨![11292, 11458, 11541, 12182, 12581, 20146], 22⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 3, 8, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 6, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 2, 6, 5], ![0, 9, 1, 8, 4, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩], ⟨49808, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨0, 11648⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 61456⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 48438⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨48438, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨61456, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨11, by decide⟩],
    95361242991177196069583310667861553146709861253356699553754637890562506687758382615494656⟩]

theorem geometryD6Chunk040_checked :
    geometryD6Chunk040.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
