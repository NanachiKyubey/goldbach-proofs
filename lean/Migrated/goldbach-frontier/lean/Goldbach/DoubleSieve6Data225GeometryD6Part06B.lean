import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk030 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5860, 6040, 6422, 6624, 6736, 11518], 12⟩, [⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 37⟩], ⟨0, 30912⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩], ⟨30912, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨3056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨51, 0⟩], ⟨52864, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨12, by decide⟩],
    95361243009696693341976569776262972418057503976354155047899104462263104259681559873847296⟩,
  ⟨⟨⟨![4888, 5216, 5272, 5464, 5632, 9528], 10⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩], ⟨0, 18896⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨17, by decide⟩],
    95361243009696693341976569776664706905177008719210132159135222813674796380285853967056896⟩]

theorem geometryD6Chunk030_checked :
    geometryD6Chunk030.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
