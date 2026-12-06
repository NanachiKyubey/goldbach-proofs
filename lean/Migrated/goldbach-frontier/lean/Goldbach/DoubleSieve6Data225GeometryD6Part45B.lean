import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk225 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2898, 2938, 3612, 3642, 3666, 4844], 6⟩, [⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨29, by decide⟩],
    95360024080275579828435881455179950474522759767608354667823012421961177845381617609080832⟩,
  ⟨⟨⟨![4939, 5053, 5802, 5869, 5930, 8407], 10⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨65, 0⟩], ⟨0, 33960⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨0, 8490⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨34, by decide⟩],
    95360024080275579828435881455179950474522759767782579239037495807937572190820370892193792⟩,
  ⟨⟨⟨![5638, 5807, 6954, 7265, 7547, 9989], 12⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 60104⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 760⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨4, by decide⟩],
    95360024080275579828442621544690772200799033723121254306152314694333212781229974350725120⟩]

theorem geometryD6Chunk225_checked :
    geometryD6Chunk225.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
