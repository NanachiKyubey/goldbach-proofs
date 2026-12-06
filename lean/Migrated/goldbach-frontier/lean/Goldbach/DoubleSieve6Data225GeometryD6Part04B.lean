import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk020 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11976, 12110, 12177, 12311, 12660, 21566], 23⟩, [⟨![2672, 2672, 2672, 2672, 2672, 4640], 5⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 107⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 173680⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨88, 0⟩], ⟨173680, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 42⟩, ⟨0, 88⟩], ⟨0, 173680⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨46, by decide⟩],
    95361243009696693341969829686752149901588262433793479409263310180668641270748077149388800⟩,
  ⟨⟨⟨![7528, 8105, 8313, 8417, 8884, 16353], 16⟩, [⟨![1392, 1568, 1568, 1568, 1698, 3006], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 9, 6, 5], ![0, 10, 11, 9, 6, 5]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 15700⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨137984, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 137984⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩], ⟨0, 137984⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨6, by decide⟩],
    95361243009696693341976569776690207655015843139805765548957207781068464396750200061820928⟩]

theorem geometryD6Chunk020_checked :
    geometryD6Chunk020.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
