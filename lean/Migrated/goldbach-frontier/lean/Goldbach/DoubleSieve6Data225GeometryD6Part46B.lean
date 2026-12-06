import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk230 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5681, 6174, 6854, 7181, 7407, 9903], 12⟩, [⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 28⟩, ⟨23, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨46360, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨23, 0⟩, ⟨60, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨46360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5242, 0⟩⟩, [1, 3, 7], [2, 4, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨10484, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 10296⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [0, 0, 5], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨26, by decide⟩],
    95360024080275579828442618150837622725811571778671539852831381553416884257411358988959744⟩,
  ⟨⟨⟨![2799, 3204, 3414, 3798, 3816, 4569], 6⟩, [⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨27, by decide⟩],
    95360024080275579828435878164170835065862904980124069976889777899463874682358600214511616⟩]

theorem geometryD6Chunk230_checked :
    geometryD6Chunk230.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
