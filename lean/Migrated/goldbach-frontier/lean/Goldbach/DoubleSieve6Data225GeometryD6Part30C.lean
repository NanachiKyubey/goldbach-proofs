import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk149 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6591, 7620, 7766, 8790, 8840, 10793], 14⟩, [⟨![464, 552, 552, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![2384, 2728, 2728, 3136, 3136, 3888], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 16⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 21656⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 43608⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 28152⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 9384⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨7, by decide⟩],
    95361238248333220909105202827862599765179556484398477564090560282219961497536853469822976⟩,
  ⟨⟨⟨![7565, 8659, 8912, 9955, 10051, 12458], 16⟩, [⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![2384, 2728, 2728, 3136, 3136, 3888], 5⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 103416⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 85304⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨5, 0⟩], ⟨0, 72504⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 24168⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨5, 0⟩], ⟨0, 54392⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 54392⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk073 massD6Chunk073_checked ⟨17, by decide⟩],
    95361238248333220909105202827862599765179556528999967961149271264090941584030583075373056⟩]

theorem geometryD6Chunk149_checked :
    geometryD6Chunk149.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
