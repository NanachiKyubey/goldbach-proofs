import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk151 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5616, 6624, 6736, 7488, 7584, 9152], 12⟩, [⟨![464, 566, 566, 640, 640, 724], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 552, 552, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 640, 640, 752], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 6, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 12992⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨31104, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨0, 192⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨18112, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨17920, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨23, by decide⟩],
    95361238248333220908889523254525394646822220363702320518701463126839636917688024587829248⟩]

theorem geometryD6Chunk151_checked :
    geometryD6Chunk151.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk152 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5639, 6582, 6750, 7396, 7538, 9295], 12⟩, [⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![480, 552, 552, 624, 624, 768], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 9, 4, 5], ![0, 10, 11, 9, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩], ⟨16200, 0⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩], ⟨0, 38192⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨56304, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 54392⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨5, 0⟩], ⟨1912, 0⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨5, 0⟩], ⟨0, 23480⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk074 massD6Chunk074_checked ⟨33, by decide⟩],
    95361238248333220908889523254525394646822220408303810915760174108710617004181754193379328⟩]

theorem geometryD6Chunk152_checked :
    geometryD6Chunk152.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
