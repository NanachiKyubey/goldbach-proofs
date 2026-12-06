import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk045 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5702, 5970, 6666, 6750, 7060, 11052], 12⟩, [⟨![464, 464, 566, 566, 612, 928], 1⟩, ⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 4], ![0, 9, 10, 2, 3, 6], ![0, 9, 10, 2, 7, 6], ![0, 9, 10, 11, 2, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41884⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 20942⟩⟩, [0, 1, 4, 7, 8], [2, 5, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 56980⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨43988, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 27438⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [1, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨4, by decide⟩],
    95361242991177196069583310757850083646165404156482400960227769393621785342898261171634176⟩]

theorem geometryD6Chunk045_checked :
    geometryD6Chunk045.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
