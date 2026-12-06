import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part18

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk203 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6652, 7246, 7302, 7784, 8880, 8936], 13⟩, [⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![464, 566, 566, 640, 682, 682], 1⟩, ⟨![464, 566, 566, 668, 668, 668], 1⟩, ⟨![464, 552, 552, 640, 696, 696], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![464, 566, 566, 640, 668, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩, ⟨![1642, 1670, 1670, 1698, 2060, 2060], 3⟩, ⟨![538, 552, 552, 566, 696, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 10, 3, 4], ![0, 6, 2, 10, 4, 7], ![0, 6, 2, 10, 7, 9]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 63352⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨6496, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 56304⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 77246⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨48380, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨48380, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 3], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk142 massD6Chunk142_checked ⟨20, by decide⟩],
    95361238248333220908889470598379548108261621474302950010872679145838661354848241689034752⟩]

theorem geometryD6Chunk203_checked :
    geometryD6Chunk203.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
