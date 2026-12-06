import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk081 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7660, 7970, 8846, 8986, 11406, 12732], 16⟩, [⟨![464, 464, 566, 566, 668, 872], 1⟩, ⟨![464, 464, 566, 566, 770, 770], 1⟩, ⟨![464, 464, 552, 552, 784, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![464, 464, 538, 566, 770, 798], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 4, 6], ![0, 1, 8, 4, 5, 9], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 4, 6], ![0, 10, 8, 4, 5, 9], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 3, 4, 6], ![0, 10, 11, 12, 4, 6], ![0, 10, 13, 8, 3, 6], ![0, 10, 13, 11, 3, 6], ![0, 10, 13, 11, 12, 6], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 3, 4, 6], ![0, 14, 2, 4, 7, 6], ![0, 14, 11, 3, 4, 5], ![0, 14, 11, 3, 4, 6], ![0, 14, 11, 12, 4, 6], ![0, 14, 15, 2, 3, 5], ![0, 14, 15, 11, 3, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 12992⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨62800, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨13368, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨49808, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨0, 37⟩], ⟨13368, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨36440, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1336⟩⟩, [6, 7, 8, 15, 16, 17, 21], [9, 10, 11, 18, 19, 20, 22]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨13368, 0⟩⟩, [6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨15700, 0⟩⟩, [9, 18], [10, 19]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨15, 0⟩, ⟨0, 7⟩], ⟨3100, 0⟩⟩, [9, 10, 18, 19], [11, 20]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨62800, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 79⟩, ⟨0, 28⟩], ⟨0, 100208⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨7, 0⟩], ⟨40752, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨7, 0⟩], ⟨34256, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 51⟩, ⟨0, 7⟩], ⟨0, 40752⟩⟩, [15, 16, 17], [21, 22]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 31400⟩⟩, [18, 19, 20], [21, 22]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10], [12, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10], [13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10], [14, 14, 10, 10, 10, 10, 10, 10, 10, 10], [15, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [16, 17, 8, 8, 8, 18, 18], [17, 8, 8, 8, 18, 18], [8, 8, 8, 18, 18], [11, 12, 19, 19], [12, 19, 19], [19, 19], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk038 massD6Chunk038_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk039 massD6Chunk039_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk040 massD6Chunk040_checked ⟨3, by decide⟩],
    95361242991177196069583310757850070596008063970223366931214382930798471610617040188997632⟩]

theorem geometryD6Chunk081_checked :
    geometryD6Chunk081.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
