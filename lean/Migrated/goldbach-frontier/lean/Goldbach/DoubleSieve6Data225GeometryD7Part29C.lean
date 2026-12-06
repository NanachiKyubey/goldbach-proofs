import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk143 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12487, 12851, 13055, 13157, 13463, 13667, 14920], 26⟩, [⟨![464, 508, 508, 508, 508, 508, 596], 1⟩, ⟨![501, 501, 501, 501, 515, 515, 566], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1568, 1744], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![2496, 2496, 2496, 2496, 2496, 2672, 2848], 5⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![501, 501, 501, 501, 501, 529, 566], 1⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![494, 508, 508, 508, 508, 508, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 3, 7, 8, 9, 10], ![0, 1, 3, 7, 4, 5, 6], ![0, 1, 3, 7, 5, 9, 10], ![0, 1, 3, 7, 5, 6, 10], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩], ⟨81680, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨36268, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 145072⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨163360, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 74⟩, ⟨0, 120⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 163360⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk073 massD7Chunk073_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk074 massD7Chunk074_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk074 massD7Chunk074_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk074 massD7Chunk074_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk074 massD7Chunk074_checked ⟨3, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054124714351686438816800930523262264931709465766363951593771954014104897629278005663491414004718370816⟩]

theorem geometryD7Chunk143_checked :
    geometryD7Chunk143.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
