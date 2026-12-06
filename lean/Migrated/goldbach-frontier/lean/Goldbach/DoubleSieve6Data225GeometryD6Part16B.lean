import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk080 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5709, 6075, 6582, 6750, 8859, 9225], 12⟩, [⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 4, 5, 11]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 28408⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨21400, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨0, 19448⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩], ⟨41400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨62800, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩, ⟨23, 0⟩], ⟨91208, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩], ⟨50360, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [0, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨20, by decide⟩],
    95361242991177196069583310757850070596008063925621876534155671948927491524123310583447552⟩,
  ⟨⟨⟨![4818, 4874, 5464, 5632, 7578, 7634], 10⟩, [⟨![464, 464, 538, 566, 784, 784], 1⟩, ⟨![501, 501, 538, 566, 747, 747], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![464, 492, 538, 566, 770, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨0, 37⟩], ⟨0, 77576⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 146192⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨88, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨125, 0⟩, ⟨74, 0⟩], ⟨196000, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨25, by decide⟩],
    95361242991177196069583310757850070596008063211998030181175889876109535328050929479974912⟩]

theorem geometryD6Chunk080_checked :
    geometryD6Chunk080.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
