import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD4Chunk006 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5720, 6490, 9028, 11162], 9⟩, [⟨![566, 566, 1104, 1364], 1⟩, ⟨![696, 696, 1104, 1104], 1⟩, ⟨![566, 696, 1104, 1234], 1⟩, ⟨![566, 798, 1002, 1234], 1⟩, ⟨![696, 872, 928, 1104], 1⟩, ⟨![640, 872, 928, 1160], 1⟩, ⟨![784, 784, 928, 1104], 1⟩, ⟨![640, 640, 928, 1392], 1⟩, ⟨![566, 566, 1002, 1466], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 3, 5], ![0, 6, 7, 5], ![0, 6, 4, 5], ![0, 8, 7, 5], ![0, 8, 3, 5], ![0, 6, 1, 4]], [
      ⟨⟨![⟨88, 0⟩, ⟨0, 88⟩, ⟨0, 153⟩], ⟨0, 168912⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 116⟩], ⟨0, 128064⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 88⟩, ⟨0, 153⟩], ⟨0, 218720⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 116⟩], ⟨0, 193720⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1104⟩⟩, [0, 1, 2], [7]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨22, 0⟩, ⟨29, 0⟩], ⟨32016, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨968, 0⟩, ⟨1584, 0⟩, ⟨3161, 0⟩], ⟨4934176, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 90656⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨44, 0⟩, ⟨109, 0⟩], ⟨170144, 0⟩⟩, [3, 4], [7]⟩,
      ⟨⟨![⟨0, 153⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 65656⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨181, 0⟩, ⟨51, 0⟩, ⟨181, 0⟩], ⟨331136, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4], [5, 2, 2, 3, 3, 4], [2, 2, 3, 3, 4], [6, 7, 7, 8], [7, 7, 8], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨29, by decide⟩],
    37623371046502703526117376⟩,
  ⟨⟨⟨![2301, 2375, 3786, 5938], 4⟩, [⟨![566, 566, 928, 1540], 1⟩, ⟨![566, 640, 928, 1466], 1⟩, ⟨![566, 566, 1002, 1466], 1⟩, ⟨![603, 603, 928, 1466], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨30, by decide⟩],
    37623370758272619431067648⟩,
  ⟨⟨⟨![2394, 2784, 4546, 4676], 4⟩, [⟨![566, 826, 1104, 1104], 1⟩, ⟨![566, 566, 1234, 1234], 1⟩, ⟨![696, 696, 1104, 1104], 1⟩, ⟨![566, 696, 1104, 1234], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨31, by decide⟩],
    37623223472541309168844800⟩,
  ⟨⟨⟨![2394, 2524, 4546, 4936], 4⟩, [⟨![566, 566, 1104, 1364], 1⟩, ⟨![566, 566, 1234, 1234], 1⟩, ⟨![696, 696, 1104, 1104], 1⟩, ⟨![566, 696, 1104, 1234], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨32, by decide⟩],
    37623223472541317756682240⟩,
  ⟨⟨⟨![2338, 3823, 3897, 4342], 4⟩, [⟨![566, 965, 965, 1104], 1⟩, ⟨![566, 928, 1002, 1104], 1⟩, ⟨![640, 928, 928, 1104], 1⟩, ⟨![566, 1002, 1002, 1030], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨33, by decide⟩],
    37547813759237807930343424⟩,
  ⟨⟨⟨![3544, 5716, 6017, 6323], 6⟩, [⟨![566, 928, 1053, 1053], 1⟩, ⟨![566, 928, 1002, 1104], 1⟩, ⟨![640, 928, 928, 1104], 1⟩, ⟨![566, 1002, 1002, 1030], 1⟩, ⟨![566, 1002, 1016, 1016], 1⟩, ⟨![640, 928, 1016, 1016], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨125, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩], ⟨196000, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨183008, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨36, by decide⟩],
    37547813759237533052502016⟩,
  ⟨⟨⟨![4926, 7822, 7924, 8128], 8⟩, [⟨![1698, 3034, 3034, 3034], 3⟩, ⟨![640, 928, 928, 1104], 1⟩, ⟨![566, 1002, 1016, 1016], 1⟩, ⟨![640, 928, 1016, 1016], 1⟩, ⟨![566, 1002, 1002, 1030], 1⟩, ⟨![816, 928, 928, 928], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 125⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 183008⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨125, 0⟩, ⟨111, 0⟩, ⟨0, 0⟩], ⟨183008, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨39, by decide⟩],
    37547813759167164308324608⟩,
  ⟨⟨⟨![2338, 3749, 3823, 4490], 4⟩, [⟨![566, 928, 928, 1178], 1⟩, ⟨![566, 965, 965, 1104], 1⟩, ⟨![640, 928, 928, 1104], 1⟩, ⟨![566, 928, 1002, 1104], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD4Chunk003 massD4Chunk003_checked ⟨40, by decide⟩],
    37547813182777055492702208⟩]

theorem geometryD4Chunk006_checked :
    geometryD4Chunk006.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
