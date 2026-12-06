import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk191 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6792, 7756, 7868, 8220, 9729, 10035], 14⟩, [⟨![464, 566, 566, 566, 719, 719], 1⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 566, 566, 640, 668, 696], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 552, 552, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 566, 733, 733], 1⟩, ⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![464, 566, 566, 640, 682, 682], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 2, 5, 6], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 5, 6, 9], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 8, 2, 6], ![0, 10, 1, 8, 6, 9], ![0, 10, 11, 1, 8, 9], ![0, 12, 1, 2, 3, 4], ![0, 12, 1, 2, 4, 7], ![0, 12, 1, 8, 2, 7], ![0, 12, 13, 8, 2, 7]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 56304⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨7924, 0⟩⟩, [0, 1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 24190⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨0, 5904⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩], ⟨189504, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨56304, 0⟩⟩, [3, 6, 7, 8, 9], [4, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 28152⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 2952⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩], ⟨141124, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩], ⟨183008, 0⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 3, 3, 3, 3, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 7, 5, 5, 5, 5], [6, 7, 5, 5, 5, 5], [7, 5, 5, 5, 5], [5, 5, 5, 5], [1, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk118 massD6Chunk118_checked ⟨17, by decide⟩],
    95361238248333220908889523254525382386854970433316791846088838593386361629403868844523520⟩]

theorem geometryD6Chunk191_checked :
    geometryD6Chunk191.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
