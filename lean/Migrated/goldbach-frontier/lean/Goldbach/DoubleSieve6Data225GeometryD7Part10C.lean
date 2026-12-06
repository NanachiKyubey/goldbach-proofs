import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk048 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5762, 6012, 6068, 6096, 6152, 6346, 6764], 12⟩, [⟨![464, 508, 508, 508, 508, 538, 566], 1⟩, ⟨![501, 501, 501, 501, 501, 529, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![508, 508, 508, 508, 508, 508, 552], 1⟩, ⟨![494, 508, 508, 508, 508, 508, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 7, 4, 5, 6], ![0, 1, 2, 7, 5, 8, 9], ![0, 1, 2, 7, 5, 6, 9], ![0, 1, 2, 10, 7, 8, 9], ![0, 11, 1, 10, 7, 8, 9]], [
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨88176, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 15⟩, ⟨0, 22⟩], ⟨0, 44704⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨60, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨88176, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨22044, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 60⟩, ⟨0, 60⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 88176⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 3, 1], [4, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨17, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266976620425514502362057266815949177710277847015832116187714059694910928363632868561994645504⟩]

theorem geometryD7Chunk048_checked :
    geometryD7Chunk048.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
