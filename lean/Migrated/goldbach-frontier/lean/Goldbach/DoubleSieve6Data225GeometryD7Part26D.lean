import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk129 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10295, 10662, 11135, 11199, 11653, 11740, 12516], 22⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 1, 7, 8, 9, 5, 6], ![0, 1, 7, 8, 2, 5, 6], ![0, 1, 7, 2, 3, 5, 6], ![0, 11, 2, 3, 4, 5, 6]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 90640⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨19, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨19, 0⟩, ⟨0, 9⟩], ⟨20320, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 119456⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 176352⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 3, 4, 1], [3, 4, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨15, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578364133293848759982726690256757662723789225060194170968723759996654218969000834463206782009344⟩]

theorem geometryD7Chunk129_checked :
    geometryD7Chunk129.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD7Chunk130 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6984, 7473, 7482, 7500, 8019, 8034, 8508], 15⟩, [⟨![464, 498, 498, 498, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![470, 498, 498, 498, 532, 538, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨16, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578231725955387018387119241287011059671506684416753879501653411003419256930965879819900754591744⟩]

theorem geometryD7Chunk130_checked :
    geometryD7Chunk130.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
